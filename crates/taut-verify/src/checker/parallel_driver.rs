//! Parallel & Cached Item Verification Driver for `Checker`.
//! Split from `checker/mod.rs` (`H15`).

use super::*;

impl CheckerCtx {
    pub(super) fn may_infer_pure_summary(&self, f: &FnDecl) -> bool {
        if !(f.is_pure || self.defs.inferred_pure_fns.contains(&f.name))
            || !f.ensures.is_empty()
            || !f.type_params.is_empty()
        {
            return false;
        }
        if f.attrs.iter().any(|a| {
            let n = a.name.as_str();
            n == "verify.opaque" || n == "opaque" || n.ends_with(".opaque")
        }) {
            return false;
        }
        if f.params.iter().any(|p| p.name == "result") {
            return false;
        }
        f.ret_ty.as_ref().is_some_and(|rt| {
            if self.is_repr_int_ty(rt) {
                return true;
            }
            let base = self.resolve_base_type(rt);
            match base {
                TypeExpr::Named { name, .. } => {
                    self.is_int_type_name(&name)
                        || matches!(name.as_str(), "List" | "Text" | "Bytes" | "Span" | "MutSpan")
                        || self.defs.records.contains_key(&name)
                }
                _ => false,
            }
        })
    }

    pub(super) fn check_all(&mut self, program: &Program) {
        self.check_all_with_options(program, false, false);
    }

    pub(super) fn apply_phase1_inferred_ensures(&mut self, f: &FnDecl, inferred_ens: &[Expr]) {
        if inferred_ens.is_empty() {
            return;
        }
        let mut anchored: Vec<Expr> = inferred_ens.to_vec();
        for e in &mut anchored {
            reanchor_expr_spans(e, f.span);
        }
        if let Some(af) = Arc::make_mut(&mut self.defs.all_fns).get_mut(&f.name) {
            if af.span == f.span {
                af.ensures.extend(anchored.clone());
            }
        }
        if let Some(ov) = Arc::make_mut(&mut self.defs.fn_overloads).get_mut(&f.name) {
            for cand in ov.iter_mut() {
                if cand.span == f.span {
                    cand.ensures.extend(anchored.clone());
                }
            }
        }
        if let Some(pf) = Arc::make_mut(&mut self.defs.pure_fns).get_mut(&f.name) {
            if pf.span == f.span {
                pf.ensures.extend(anchored.clone());
            }
        }
        if let Some(pov) = Arc::make_mut(&mut self.defs.pure_fn_overloads).get_mut(&f.name) {
            for cand in pov.iter_mut() {
                if cand.span == f.span {
                    cand.ensures.extend(anchored.clone());
                }
            }
        }
    }

    fn verify_items_cached_parallel(
        &mut self,
        items: &[&Item],
        program: &Program,
        env_index: Option<&crate::db::FnEnvIndex>,
        use_fn_cache: bool,
        recording: bool,
        force_serial: bool,
        apply_phase1_summaries: bool,
    ) {
        if items.is_empty() {
            return;
        }

        let mut results: Vec<Option<(Option<String>, ItemCheckDelta)>> =
            (0..items.len()).map(|_| None).collect();
        let mut misses: Vec<(usize, Option<String>, &Item)> = Vec::new();

        #[cfg(not(target_arch = "wasm32"))]
        let parallel_lookup = env_index.is_some()
            && !force_serial
            && std::env::var_os("TAUT_SERIAL_VERIFY").is_none()
            && items.len() >= 16;
        #[cfg(target_arch = "wasm32")]
        let parallel_lookup = false;

        if parallel_lookup {
            #[cfg(not(target_arch = "wasm32"))]
            {
                let env_idx = env_index.unwrap();
                let collect_sem = self.smt.collect_semantic;
                let retain_mem = self.smt.retain_fn_mem_cache;
                let n_threads = std::thread::available_parallelism()
                    .map(|n| n.get())
                    .unwrap_or(1)
                    .clamp(1, 8)
                    .min(items.len());
                let next_idx = std::sync::atomic::AtomicUsize::new(0);
                let lookup_out: Vec<std::sync::Mutex<Option<(String, Option<ItemCheckDelta>)>>> =
                    (0..items.len()).map(|_| std::sync::Mutex::new(None)).collect();
                let out_ref = &lookup_out;
                std::thread::scope(|s| {
                    for _ in 0..n_threads {
                        let next_ref = &next_idx;
                        s.spawn(move || loop {
                            let idx = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            if idx >= items.len() {
                                break;
                            }
                            let item = items[idx];
                            let key = crate::db::compute_fn_item_key_with_opts(
                                env_idx, item, program, collect_sem,
                            );
                            let hit = crate::db::load_fn_delta_cached_for_item_with_opts(
                                &key, item, program, retain_mem,
                            );
                            *out_ref[idx].lock().unwrap() = Some((key, hit));
                        });
                    }
                });
                for (idx, slot) in lookup_out.into_iter().enumerate() {
                    if let Some((key, hit_opt)) = slot.into_inner().unwrap() {
                        if let Some(hit) = hit_opt {
                            results[idx] = Some((None, hit));
                        } else {
                            misses.push((idx, Some(key), items[idx]));
                        }
                    }
                }
            }
        } else {
            for (idx, item) in items.iter().enumerate() {
                if let Some(env_idx) = env_index {
                    let key = crate::db::compute_fn_item_key_with_opts(
                        env_idx,
                        item,
                        program,
                        self.smt.collect_semantic,
                    );
                    if let Some(hit) = crate::db::load_fn_delta_cached_for_item_with_opts(
                        &key,
                        item,
                        program,
                        self.smt.retain_fn_mem_cache,
                    ) {
                        results[idx] = Some((None, hit));
                        continue;
                    }
                    misses.push((idx, Some(key), *item));
                } else {
                    misses.push((idx, None, *item));
                }
            }
        }

        let commit_results = |ctx: &mut Self,
                              results: Vec<Option<(Option<String>, ItemCheckDelta)>>,
                              items: &[&Item]| {
            for (idx, slot) in results.into_iter().enumerate() {
                if let Some((_, delta)) = slot {
                    let inf_ens = if apply_phase1_summaries {
                        delta.inferred_ensures.clone()
                    } else {
                        Vec::new()
                    };
                    if ctx.smt.collect_pkg_meta {
                        let fid = crate::db::item_file_id(items[idx]) as usize;
                        let pid = program.file_packages.get(fid).copied().unwrap_or(0);
                        let acc = ctx.acc.per_pkg_acc.entry(pid).or_default();
                        acc.proofs.extend(delta.proofs.iter().cloned());
                        acc.warnings.extend(delta.warnings.iter().cloned());
                        acc.bounds_checks_elided += delta.proved_safe_indices.len();
                        acc.overflow_free_ops += delta.proved_no_overflow.len();
                        acc.nonzero_divs_proved += delta.proved_nonzero_divs.len();
                        acc.infallible_casts += delta.infallible_casts.len();
                        acc.farkas_kernel_audited += delta.farkas_kernel_audited;
                        if let Item::Fn(f) = items[idx]
                            && (f.is_pub || f.is_pub_pkg)
                        {
                            if !inf_ens.is_empty() {
                                acc.pub_inferred_ensures
                                    .insert(f.name.clone(), inf_ens.clone());
                            }
                            if let Some(sm) = delta.fn_summaries.get(&f.name) {
                                acc.pub_fn_summaries.insert(f.name.clone(), sm.clone());
                            }
                        }
                    }
                    ctx.apply_delta(delta);
                    if apply_phase1_summaries
                        && !inf_ens.is_empty()
                        && let Item::Fn(f) = items[idx]
                    {
                        ctx.apply_phase1_inferred_ensures(f, &inf_ens);
                    }
                }
            }
        };

        if misses.is_empty() {
            commit_results(self, results, items);
            return;
        }

        #[cfg(target_arch = "wasm32")]
        let _ = force_serial;
        #[cfg(not(target_arch = "wasm32"))]
        {
            enum VerifyWork<'a> {
                WholeItem {
                    miss_idx: usize,
                    slot_idx: usize,
                    span_sz: usize,
                    item: &'a Item,
                },
                ImplHeader {
                    miss_idx: usize,
                    slot_idx: usize,
                    imp: &'a ImplDecl,
                },
                InherentMethod {
                    miss_idx: usize,
                    slot_idx: usize,
                    span_sz: usize,
                    imp: &'a ImplDecl,
                    method_idx: usize,
                },
            }
            let mut work_units: Vec<VerifyWork<'_>> = Vec::with_capacity(misses.len());
            let mut miss_slot_counts: Vec<usize> = Vec::with_capacity(misses.len());
            let mut has_split_impl = false;
            for (mi, (_, _, item)) in misses.iter().enumerate() {
                match item {
                    Item::Impl(imp) if imp.interface.is_none() && imp.methods.len() >= 2 => {
                        has_split_impl = true;
                        miss_slot_counts.push(1 + imp.methods.len());
                        work_units.push(VerifyWork::ImplHeader {
                            miss_idx: mi,
                            slot_idx: 0,
                            imp,
                        });
                        for (m_idx, m) in imp.methods.iter().enumerate() {
                            work_units.push(VerifyWork::InherentMethod {
                                miss_idx: mi,
                                slot_idx: 1 + m_idx,
                                span_sz: m.span.end.saturating_sub(m.span.start),
                                imp,
                                method_idx: m_idx,
                            });
                        }
                    }
                    _ => {
                        let span_sz = match item {
                            Item::Fn(f) => f.span.end.saturating_sub(f.span.start),
                            Item::Impl(imp) => imp.span.end.saturating_sub(imp.span.start),
                            _ => 0,
                        };
                        miss_slot_counts.push(1);
                        work_units.push(VerifyWork::WholeItem {
                            miss_idx: mi,
                            slot_idx: 0,
                            span_sz,
                            item,
                        });
                    }
                }
            }

            let allow_parallel = !recording
                && !force_serial
                && std::env::var_os("TAUT_SERIAL_VERIFY").is_none()
                && (misses.len() >= 2 || (has_split_impl && work_units.len() >= 2));

            if allow_parallel {
                work_units.sort_by(|a, b| {
                    let sz = |w: &VerifyWork<'_>| match w {
                        VerifyWork::WholeItem { span_sz, .. } => *span_sz,
                        VerifyWork::InherentMethod { span_sz, .. } => *span_sz,
                        VerifyWork::ImplHeader { .. } => 1,
                    };
                    sz(b).cmp(&sz(a))
                });
                let trace_timing = std::env::var_os("TAUT_TRACE_TIMING").is_some();
                let n_threads = std::thread::available_parallelism()
                    .map(|n| n.get())
                    .unwrap_or(1)
                    .clamp(1, 8)
                    .min(work_units.len());
                if n_threads > 1 {
                    let next_idx = std::sync::atomic::AtomicUsize::new(0);
                    let out_slots: Vec<Vec<std::sync::Mutex<Option<ItemCheckDelta>>>> =
                        miss_slot_counts
                            .iter()
                            .map(|&cnt| (0..cnt).map(|_| std::sync::Mutex::new(None)).collect())
                            .collect();
                    let work_ref = &work_units;
                    let out_ref = &out_slots;
                    let base_ctx: &CheckerCtx = &*self;
                    std::thread::scope(|s| {
                        for _ in 0..n_threads {
                            let next_ref = &next_idx;
                            std::thread::Builder::new()
                                .stack_size(16 * 1024 * 1024)
                                .spawn_scoped(s, move || {
                                    let mut worker = base_ctx.fork_worker();
                                    loop {
                                        let wi = next_ref
                                            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                        if wi >= work_ref.len() {
                                            break;
                                        }
                                        let t0 = if trace_timing {
                                            Some(std::time::Instant::now())
                                        } else {
                                            None
                                        };
                                        let (miss_idx, slot_idx, label) = match &work_ref[wi] {
                                            VerifyWork::WholeItem {
                                                miss_idx,
                                                slot_idx,
                                                item,
                                                ..
                                            } => {
                                                match item {
                                                    Item::Fn(f) => worker.check_fn(f),
                                                    Item::Impl(imp) => worker.check_impl(imp),
                                                    _ => {}
                                                }
                                                let lbl = if trace_timing {
                                                    match item {
                                                        Item::Fn(f) => f.name.clone(),
                                                        Item::Impl(imp) => format!(
                                                            "impl {}",
                                                            imp.target_ty.display_name()
                                                        ),
                                                        _ => "item".into(),
                                                    }
                                                } else {
                                                    String::new()
                                                };
                                                (*miss_idx, *slot_idx, lbl)
                                            }
                                            VerifyWork::ImplHeader {
                                                miss_idx,
                                                slot_idx,
                                                imp,
                                            } => {
                                                worker.check_impl_inherent_header(imp);
                                                let lbl = if trace_timing {
                                                    format!(
                                                        "impl {} [hdr]",
                                                        imp.target_ty.display_name()
                                                    )
                                                } else {
                                                    String::new()
                                                };
                                                (*miss_idx, *slot_idx, lbl)
                                            }
                                            VerifyWork::InherentMethod {
                                                miss_idx,
                                                slot_idx,
                                                imp,
                                                method_idx,
                                                ..
                                            } => {
                                                worker.check_impl_inherent_method(imp, *method_idx);
                                                let lbl = if trace_timing {
                                                    format!(
                                                        "{}::{}",
                                                        imp.target_ty.display_name(),
                                                        imp.methods[*method_idx].name
                                                    )
                                                } else {
                                                    String::new()
                                                };
                                                (*miss_idx, *slot_idx, lbl)
                                            }
                                        };
                                        if let Some(start) = t0 {
                                            let ms = start.elapsed().as_secs_f64() * 1000.0;
                                            if ms >= 100.0 {
                                                eprintln!("[taut-timing] {:<40} {:8.1}ms", label, ms);
                                            }
                                        }
                                        let delta = worker.take_delta();
                                        worker.reset_per_fn_scratch();
                                        *out_ref[miss_idx][slot_idx].lock().unwrap() = Some(delta);
                                    }
                                })
                                .expect("spawn verifier worker");
                        }
                    });
                    let mut to_persist: Vec<(&str, &Item, usize)> = Vec::new();
                    for (mi, (orig_idx, key_opt, item)) in misses.iter().enumerate() {
                        let mut merged: Option<ItemCheckDelta> = None;
                        for slot in &out_slots[mi] {
                            if let Some(d) = slot.lock().unwrap().take() {
                                if let Some(ref mut acc) = merged {
                                    acc.extend_from(d);
                                } else {
                                    merged = Some(d);
                                }
                            }
                        }
                        if let Some(delta) = merged {
                            if let Some(k) = key_opt
                                && delta.diagnostics.is_empty()
                            {
                                to_persist.push((k.as_str(), *item, *orig_idx));
                            }
                            results[*orig_idx] = Some((None, delta));
                        }
                    }
                    drop(out_slots);
                    if !to_persist.is_empty() {
                        if to_persist.len() >= 16 && n_threads > 1 {
                            let retain_mem = self.smt.retain_fn_mem_cache;
                            let next_p = std::sync::atomic::AtomicUsize::new(0);
                            let persist_ref = &to_persist;
                            let res_ref = &results;
                            std::thread::scope(|s| {
                                for _ in 0..n_threads.min(persist_ref.len()) {
                                    let np = &next_p;
                                    s.spawn(move || loop {
                                        let pi = np.fetch_add(
                                            1,
                                            std::sync::atomic::Ordering::Relaxed,
                                        );
                                        if pi >= persist_ref.len() {
                                            break;
                                        }
                                        let (k, item, orig_idx) = persist_ref[pi];
                                        if let Some((_, delta)) = &res_ref[orig_idx] {
                                            crate::db::store_fn_delta_cached_for_item_with_opts(
                                                k, item, program, delta, retain_mem,
                                            );
                                        }
                                    });
                                }
                            });
                        } else {
                            for (k, item, orig_idx) in to_persist {
                                if let Some((_, delta)) = &results[orig_idx] {
                                    crate::db::store_fn_delta_cached_for_item_with_opts(
                                        k,
                                        item,
                                        program,
                                        delta,
                                        self.smt.retain_fn_mem_cache,
                                    );
                                }
                            }
                        }
                    }
                    commit_results(self, results, items);
                    return;
                }
            }
        }

        // Sequential fallback (small miss counts, WASM, `--emit-proofs`, or `TAUT_SERIAL_VERIFY=1`)
        if use_fn_cache {
            let mut worker = self.fork_worker();
            for (orig_idx, key_opt, item) in misses {
                match item {
                    Item::Fn(f) => worker.check_fn(f),
                    Item::Impl(imp) => worker.check_impl(imp),
                    _ => {}
                }
                let delta = worker.take_delta();
                worker.reset_per_fn_scratch();
                if let Some(ref k) = key_opt {
                    crate::db::store_fn_delta_cached_for_item_with_opts(
                        k,
                        item,
                        program,
                        &delta,
                        self.smt.retain_fn_mem_cache,
                    );
                }
                results[orig_idx] = Some((None, delta));
            }
            drop(worker);
            commit_results(self, results, items);
        } else {
            for (_, _, item) in misses {
                let p_before = self.acc.proofs.len();
                let w_before = self.acc.warnings.len();
                let b_before = self.acc.proved_safe_indices.len();
                let o_before = self.acc.proved_no_overflow.len();
                let d_before = self.acc.proved_nonzero_divs.len();
                let c_before = self.acc.infallible_casts.len();
                let f_before = self.acc.farkas_kernel_audited;
                match item {
                    Item::Fn(f) => self.check_fn(f),
                    Item::Impl(imp) => self.check_impl(imp),
                    _ => {}
                }
                if self.smt.collect_pkg_meta {
                    let fid = crate::db::item_file_id(item) as usize;
                    let pid = program.file_packages.get(fid).copied().unwrap_or(0);
                    let acc = self.acc.per_pkg_acc.entry(pid).or_default();
                    acc.proofs.extend(self.acc.proofs[p_before..].iter().cloned());
                    acc.warnings.extend(self.acc.warnings[w_before..].iter().cloned());
                    acc.bounds_checks_elided += self.acc.proved_safe_indices.len().saturating_sub(b_before);
                    acc.overflow_free_ops += self.acc.proved_no_overflow.len().saturating_sub(o_before);
                    acc.nonzero_divs_proved += self.acc.proved_nonzero_divs.len().saturating_sub(d_before);
                    acc.infallible_casts += self.acc.infallible_casts.len().saturating_sub(c_before);
                    acc.farkas_kernel_audited += self.acc.farkas_kernel_audited.saturating_sub(f_before);
                    if let Item::Fn(f) = item
                        && (f.is_pub || f.is_pub_pkg)
                        && let Some(sm) = self.acc.fn_summaries.get(&f.name)
                    {
                        acc.pub_fn_summaries.insert(f.name.clone(), sm.clone());
                    }
                }
                self.reset_per_fn_scratch();
            }
        }
    }

    pub(super) fn check_all_with_options(
        &mut self,
        program: &Program,
        force_serial: bool,
        bypass_fn_cache: bool,
    ) {
        let mut attr_decls: BTreeMap<String, AttrDecl> = BTreeMap::new();
        for item in &program.items {
            if let Item::AttrDecl(a) = item {
                attr_decls.insert(a.canonical().to_string(), a.clone());
                attr_decls.insert(a.name.clone(), a.clone());
            }
        }
        let already_reported_spans: BTreeSet<(u32, usize, usize)> = program
            .comptime_diagnostics
            .iter()
            .filter(|d| d.code == "E0216" || d.code == "E0105")
            .map(|d| (d.span.file_id, d.span.start, d.span.end))
            .collect();
        for item in &program.items {
            let item_fid = crate::db::item_file_id(item) as usize;
            let item_pid = program.file_packages.get(item_fid).copied().unwrap_or(0);
            if self.acc.skipped_pkg_ids.contains(&item_pid) {
                // Package was already verified via `.tautmeta`; still surface its proved niche
                // layout metadata into `VerifiedHir` so downstream lowering stays consistent.
                match item {
                    Item::TypeAlias(ta) => {
                        if let Some(spec) = self.defs.layout.niches.get(&ta.name).copied() {
                            self.acc.hir.niche_types.insert(ta.name.clone(), spec);
                        }
                    }
                    Item::Enum(e) => {
                        if let Some(spec) = self.defs.layout.niches.get(&e.name).copied() {
                            self.acc.hir.niche_types.insert(e.name.clone(), spec);
                        }
                    }
                    _ => {}
                }
                continue;
            }
            let decl_proofs_before = self.acc.proofs.len();
            let decl_warnings_before = self.acc.warnings.len();
            match item {
                Item::Fn(d) => self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans),
                Item::Record(d) => {
                    self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans);
                    for f in &d.fields {
                        self.validate_attr_list(&f.attrs, &attr_decls, &already_reported_spans);
                    }
                }
                Item::Enum(d) => self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans),
                Item::Interface(d) => {
                    self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans);
                    for m in &d.methods {
                        self.validate_attr_list(&m.attrs, &attr_decls, &already_reported_spans);
                    }
                }
                Item::Impl(d) => {
                    self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans);
                    for m in &d.methods {
                        self.validate_attr_list(&m.attrs, &attr_decls, &already_reported_spans);
                    }
                }
                Item::TypeAlias(d) => self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans),
                Item::ExternFn(d) => self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans),
                Item::Bitfield(d) => self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans),
                Item::Union(d) => self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans),
                Item::Const(d) => self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans),
                Item::AttrDecl(d) => self.validate_attr_list(&d.attrs, &attr_decls, &already_reported_spans),
                _ => {}
            }
            self.validate_wave7_systems_attrs(item);
            match item {
                Item::Record(r) => {
                    let prev_fid = self.fn_state.cur_file_id;
                    if r.span.file_id != 0 {
                        self.fn_state.cur_file_id = r.span.file_id;
                    }
                    self.check_gpu_struct_decl(r);
                    self.check_record_bitfields(r);
                    let prev_tp = self.fn_state.cur_type_params.clone();
                    let prev_bounds = self.fn_state.cur_type_param_bounds.clone();
                    for tp in &r.type_params {
                        self.fn_state.cur_type_params.insert(tp.clone());
                    }
                    for (k, v) in &r.type_param_bounds {
                        self.fn_state.cur_type_param_bounds.insert(k.clone(), v.clone());
                    }
                    for f in &r.fields {
                        self.check_type_bounds(&f.ty, f.span);
                        if let Some(def) = &f.default
                            && !self.type_depends_on_active_tparam(&f.ty)
                        {
                            let actual_ty =
                                self.infer_expr_type_expected(def, Some(&f.ty), &BTreeMap::new());
                            if !self.types_compatible(&f.ty, &actual_ty) {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0205".into(),
                                    message: format!(
                                        "default value for field `{}` of `{}` expects `{}`, found `{}`",
                                        f.name,
                                        r.name,
                                        f.ty.display_name(),
                                        actual_ty.display_name()
                                    ),
                                    span: def.span,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            }
                        }
                    }
                    self.fn_state.cur_type_params = prev_tp;
                    self.fn_state.cur_type_param_bounds = prev_bounds;
                    self.fn_state.cur_file_id = prev_fid;
                }
                Item::Enum(e) => {
                    let prev_fid = self.fn_state.cur_file_id;
                    if e.span.file_id != 0 {
                        self.fn_state.cur_file_id = e.span.file_id;
                    }
                    let prev_tp = self.fn_state.cur_type_params.clone();
                    let prev_bounds = self.fn_state.cur_type_param_bounds.clone();
                    for tp in &e.type_params {
                        self.fn_state.cur_type_params.insert(tp.clone());
                    }
                    for (k, v) in &e.type_param_bounds {
                        self.fn_state.cur_type_param_bounds.insert(k.clone(), v.clone());
                    }
                    for v in &e.variants {
                        for f in &v.fields {
                            self.check_type_bounds(&f.ty, f.span);
                        }
                    }
                    let explicit_repr_ty = taut_syntax::layout::explicit_int_repr_attr(&e.attrs);
                    let has_int_repr = explicit_repr_ty.is_some();
                    let has_explicit_disc = e.variants.iter().any(|v| v.discriminant.is_some());
                    let discs_res = if has_int_repr || has_explicit_disc {
                        let r = taut_syntax::layout::enum_variant_discriminants(e);
                        if let Err(ref msg) = r {
                            self.acc.diagnostics.push(Diagnostic {
                                code: "E0201".into(),
                                message: msg.clone(),
                                span: e.span,
                                notes: vec![
                                    "enums with `@ffi.repr(<IntTy>)` or explicit `= N` discriminants must have unit-only variants with distinct in-range discriminants".into(),
                                ],
                                counterexample: BTreeMap::new(), counterexample_kind: None,
                            });
                        }
                        Some(r)
                    } else {
                        None
                    };
                    if let Some(raw_niche) = taut_syntax::layout::extract_niche_attr_raw(&e.attrs) {
                        match raw_niche {
                            Err((msg, sp)) => {
                                self.acc.diagnostics.push(Diagnostic {
                                    code: "E0806".into(),
                                    message: format!("invalid `@layout.niche` on enum `{}`: {}", e.name, msg),
                                    span: sp,
                                    notes: vec![],
                                    counterexample: BTreeMap::new(), counterexample_kind: None,
                                });
                            }
                            Ok((_, attr_span)) => {
                                if !e.type_params.is_empty() {
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0806".into(),
                                        message: format!(
                                            "`@layout.niche(...)` is not supported on generic enum `{}`",
                                            e.name
                                        ),
                                        span: attr_span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                    });
                                } else if explicit_repr_ty
                                    .as_ref()
                                    .is_some_and(|rt| self.defs.layout.has_target_dependent_niche_int(rt))
                                {
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0806".into(),
                                        message: format!(
                                            "`@layout.niche(...)` on enum `{}` cannot use target-dependent `@ffi.repr(...)` integer; use an explicit fixed-width integer (`Int8`..`Int64`, `UInt8`..`UInt64`)",
                                            e.name
                                        ),
                                        span: attr_span,
                                        notes: vec![],
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                    });
                                } else if let Some(sk) = taut_syntax::layout::enum_repr_int_scalar(e) {
                                    match taut_syntax::layout::parse_niche_spec_for_scalar(&e.attrs, sk) {
                                        Some(Ok((spec, _))) => {
                                            if let Some(Ok(discs)) = discs_res {
                                                if let Some((vname, d)) = discs.iter().find(|(_, d)| {
                                                    let dv = if sk == ScalarKind::U64 {
                                                        i128::from(*d as u64)
                                                    } else {
                                                        i128::from(*d)
                                                    };
                                                    dv == spec.value_i128
                                                }) {
                                                    self.acc.diagnostics.push(Diagnostic {
                                                        code: "E0412".into(),
                                                        message: format!(
                                                            "invalid `@layout.niche({})` on enum `{}`: collides with variant `{}.{}` (= {})",
                                                            spec.value_i128, e.name, e.name, vname, d
                                                        ),
                                                        span: attr_span,
                                                        notes: vec![
                                                            "choose a sentinel value inside the `@ffi.repr(...)` integer range that is not used by any variant".into(),
                                                        ],
                                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                                    });
                                                } else {
                                                    self.acc.hir.niche_types.insert(e.name.clone(), spec);
                                                    self.push_proof_for_fn(
                                                        e.name.clone(),
                                                        ObligationKind::Safety,
                                                        ObligationCategory::OtherSafety,
                                                        ProofTier::L0Fast,
                                                        attr_span,
                                                        format!(
                                                            "`@layout.niche({})` disjoint from `{}` enum discriminants",
                                                            spec.value_i128, e.name
                                                        ),
                                                    );
                                                }
                                            }
                                        }
                                        Some(Err((msg, sp))) => {
                                            self.acc.diagnostics.push(Diagnostic {
                                                code: "E0806".into(),
                                                message: format!("invalid `@layout.niche` on enum `{}`: {}", e.name, msg),
                                                span: sp,
                                                notes: vec![],
                                                counterexample: BTreeMap::new(), counterexample_kind: None,
                                            });
                                        }
                                        None => {}
                                    }
                                } else {
                                    self.acc.diagnostics.push(Diagnostic {
                                        code: "E0806".into(),
                                        message: format!(
                                            "`@layout.niche(...)` on enum `{}` requires `@ffi.repr(<IntTy>)` on a unit-only enum",
                                            e.name
                                        ),
                                        span: attr_span,
                                        notes: vec![
                                            "annotate the unit enum with `@ffi.repr(UInt8|UInt16|UInt32|UInt64|Int8..Int64)` alongside `@layout.niche(...)`".into(),
                                        ],
                                        counterexample: BTreeMap::new(), counterexample_kind: None,
                                    });
                                }
                            }
                        }
                    }
                    self.fn_state.cur_type_params = prev_tp;
                    self.fn_state.cur_type_param_bounds = prev_bounds;
                    self.fn_state.cur_file_id = prev_fid;
                }
                Item::TypeAlias(ta) => {
                    let prev_fid = self.fn_state.cur_file_id;
                    if ta.span.file_id != 0 {
                        self.fn_state.cur_file_id = ta.span.file_id;
                    }
                    let prev_tp = self.fn_state.cur_type_params.clone();
                    let prev_bounds = self.fn_state.cur_type_param_bounds.clone();
                    for tp in &ta.type_params {
                        self.fn_state.cur_type_params.insert(tp.clone());
                    }
                    for (k, v) in &ta.type_param_bounds {
                        self.fn_state.cur_type_param_bounds.insert(k.clone(), v.clone());
                    }
                    self.check_type_bounds(&ta.base, ta.span);
                    self.check_distinct_type_alias_decl(ta);
                    self.fn_state.cur_type_params = prev_tp;
                    self.fn_state.cur_type_param_bounds = prev_bounds;
                    self.fn_state.cur_file_id = prev_fid;
                }
                Item::Bitfield(bf) => self.check_bitfield_decl(bf),
                Item::Const(c) => self.check_const_decl(c),
                Item::Interface(iface) => {
                    crate::spec_audit::enforce_interface_unique_result(self, iface);
                }
                _ => {}
            }
            if self.smt.collect_pkg_meta {
                if self.acc.proofs.len() > decl_proofs_before {
                    self.acc.per_pkg_acc
                        .entry(item_pid)
                        .or_default()
                        .proofs
                        .extend(self.acc.proofs[decl_proofs_before..].iter().cloned());
                }
                if self.acc.warnings.len() > decl_warnings_before {
                    self.acc.per_pkg_acc
                        .entry(item_pid)
                        .or_default()
                        .warnings
                        .extend(self.acc.warnings[decl_warnings_before..].iter().cloned());
                }
            }
        }

        // Phase 1: non-generic `pure fn`s without explicit `ensures` (and not `@verify.opaque`)
        // run in bottom-up topological waves with persistent per-function `fn_v29` caching
        // (including cached `inferred_ensures`) and multi-core wave parallelism so 1-line edits
        // reuse every unchanged Phase-1 function and cold builds utilize all cores.
        let phase1_items: Vec<&Item> = program
            .items
            .iter()
            .filter(|item| {
                let fid = crate::db::item_file_id(item) as usize;
                let pid = program.file_packages.get(fid).copied().unwrap_or(0);
                !self.acc.skipped_pkg_ids.contains(&pid)
                    && matches!(item, Item::Fn(f) if self.may_infer_pure_summary(f))
            })
            .collect();
        let mut phase2_by_pkg: BTreeMap<u32, Vec<&Item>> = BTreeMap::new();
        for item in &program.items {
            let fid = crate::db::item_file_id(item) as usize;
            let pid = program.file_packages.get(fid).copied().unwrap_or(0);
            if self.acc.skipped_pkg_ids.contains(&pid) {
                continue;
            }
            match item {
                Item::Fn(f) if !self.may_infer_pure_summary(f) => {
                    phase2_by_pkg.entry(pid).or_default().push(item);
                }
                Item::Impl(_) => {
                    phase2_by_pkg.entry(pid).or_default().push(item);
                }
                _ => {}
            }
        }

        let recording = crate::smt::is_proof_recording();
        let has_work = !phase1_items.is_empty() || !phase2_by_pkg.is_empty();
        let use_fn_cache =
            has_work && !recording && !bypass_fn_cache && !crate::db::fn_mem_cache_disabled();
        let env_index = if use_fn_cache {
            let need_std_keys = phase1_items
                .iter()
                .copied()
                .chain(phase2_by_pkg.values().flat_map(|v| v.iter().copied()))
                .any(|it| {
                    let fid = crate::db::item_file_id(it) as usize;
                    program
                        .source_files
                        .get(fid)
                        .is_some_and(|p| crate::db::canonical_std_rel_path(p).is_some())
                });
            let sem_env = crate::db::FnEnvSemantics {
                all_fns: &self.defs.all_fns,
                fn_modifies: Some(&self.defs.fn_modifies),
                inferred_pure_methods: Some(&self.defs.inferred_pure_methods),
                non_total_fns: Some(&self.defs.non_total_fns),
                inferred_ghost_fns: Some(&self.defs.inferred_ghost_fns),
                recursive_sccs: Some(&self.defs.recursive_sccs),
                single_shot_hof_params: Some(&self.defs.single_shot_hof_params),
                model_check_fns: Some(&self.defs.model_check_fns),
            };
            Some(crate::db::compute_fn_env_index_with_opts(
                program,
                &sem_env,
                &self.acc.skipped_pkg_pub_digests,
                need_std_keys,
            ))
        } else {
            None
        };
        crate::rss_profile::checkpoint("verify:after_fn_env_index");

        if !phase1_items.is_empty() {
            let (waves, cyclic_seq) =
                fn_check_pure_summary::group_phase1_pure_fns_into_waves(phase1_items);
            for wave in waves {
                self.verify_items_cached_parallel(
                    &wave,
                    program,
                    env_index.as_ref(),
                    use_fn_cache,
                    recording,
                    force_serial,
                    true,
                );
            }
            // Cyclic mutual-recursion Phase-1 items run sequentially in deterministic DFS order.
            for item in cyclic_seq {
                let single = [item];
                self.verify_items_cached_parallel(
                    &single,
                    program,
                    env_index.as_ref(),
                    use_fn_cache,
                    recording,
                    true,
                    true,
                );
            }
        }
        crate::rss_profile::checkpoint("verify:after_phase1_waves");

        // Phase 2: stream remaining `Item::Fn` and `Item::Impl` items in bounded topological
        // per-package waves (upstream packages first, max ~128 items per wave) so in-flight
        // `out_slots` `ItemCheckDelta`s and worker allocator slabs are immediately merged and
        // reclaimed at wave boundaries rather than accumulating across all 1,000+ functions!
        let topo_pkgs = topo_order_program_packages(program, &phase2_by_pkg);
        let mut ordered_phase2: Vec<&Item> = Vec::new();
        for pid in topo_pkgs {
            if let Some(mut bucket) = phase2_by_pkg.remove(&pid) {
                ordered_phase2.append(&mut bucket);
            }
        }
        for (_, mut rem) in phase2_by_pkg {
            ordered_phase2.append(&mut rem);
        }
        // Phase 2: run all remaining `Item::Fn` and `Item::Impl` items in one global LPT
        // (Longest-Processing-Time-first, descending `span_sz`) work-stealing pass so giant
        // functions across packages never stall worker cores behind per-chunk join barriers,
        // then reclaim worker allocator slabs immediately after merging deltas.
        self.verify_items_cached_parallel(
            &ordered_phase2,
            program,
            env_index.as_ref(),
            use_fn_cache,
            recording,
            force_serial,
            false,
        );
        if ordered_phase2.len() > 128 {
            crate::rss_profile::release_allocator_memory();
        }
        self.enforce_trait_law_certificates();
        crate::rss_profile::checkpoint("verify:after_phase2");
    }
}

/// Deterministic post-order DFS topological sort over `pkg_id`s from `program.file_visibility`
/// (upstream dependencies precede downstream dependents).
fn topo_order_program_packages(
    program: &Program,
    present_pkgs: &BTreeMap<u32, Vec<&Item>>,
) -> Vec<u32> {
    let mut edges: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    for (fid, vis) in program.file_visibility.iter().enumerate() {
        let own = program
            .file_packages
            .get(fid)
            .copied()
            .unwrap_or(vis.own_pkg_id);
        let entry = edges.entry(own).or_default();
        for &dpid in vis
            .glob_pkgs
            .iter()
            .chain(vis.direct_items.values().flatten())
            .chain(vis.qualified_spans.values().flatten())
            .chain(vis.imported_namespaces.values().flat_map(|(ps, _)| ps.iter()))
        {
            if dpid != own {
                entry.insert(dpid);
            }
        }
    }
    let mut visited: BTreeSet<u32> = BTreeSet::new();
    let mut active: BTreeSet<u32> = BTreeSet::new();
    let mut order: Vec<u32> = Vec::with_capacity(present_pkgs.len());

    fn dfs(
        u: u32,
        edges: &BTreeMap<u32, BTreeSet<u32>>,
        present: &BTreeMap<u32, Vec<&Item>>,
        visited: &mut BTreeSet<u32>,
        active: &mut BTreeSet<u32>,
        order: &mut Vec<u32>,
    ) {
        if !visited.insert(u) {
            return;
        }
        active.insert(u);
        if let Some(deps) = edges.get(&u) {
            for &v in deps {
                if !active.contains(&v) {
                    dfs(v, edges, present, visited, active, order);
                }
            }
        }
        active.remove(&u);
        if present.contains_key(&u) {
            order.push(u);
        }
    }

    for &pid in present_pkgs.keys() {
        dfs(pid, &edges, present_pkgs, &mut visited, &mut active, &mut order);
    }
    order
}
