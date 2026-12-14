use super::*;

impl ProjectLoader {
    pub(super) fn alloc_package_id(&mut self) -> u32 {
        let id = self.next_package_id;
        self.next_package_id += 1;
        id
    }

    fn format_package_cycle(&self, repeated: &PackageKey) -> String {
        let label = |k: &PackageKey| -> String {
            let p = match k {
                PackageKey::Dir(d) | PackageKey::Script(d) => d,
            };
            p.file_name()
                .and_then(|s| s.to_str())
                .map(|s| s.to_string())
                .unwrap_or_else(|| p.display().to_string())
        };
        let start = self
            .loading_stack
            .iter()
            .position(|k| k == repeated)
            .unwrap_or(0);
        let mut chain: Vec<String> = self.loading_stack[start..].iter().map(label).collect();
        chain.push(label(repeated));
        format!("error[E0111]: circular package dependency: {}", chain.join(" -> "))
    }

    pub(super) fn load_dir_package(
        &mut self,
        dir: &Path,
        mode: LoadMode,
        manifest: Option<&TautManifest>,
        is_root: bool,
    ) -> Result<PackageExports, String> {
        let key = PackageKey::Dir(dir.to_path_buf());
        if let Some(exp) = self.visited.get(&key) {
            return Ok(exp.clone());
        }
        if !self.loading.insert(key.clone()) {
            // Direct self-import of the currently loading directory (e.g. a file inside `std/proof`
            // writing `import std.proof`) is a harmless no-op; multi-package cycles (`A -> B -> A`)
            // fail closed with the exact dependency chain.
            if self.loading_stack.last() == Some(&key) {
                return Ok(PackageExports::default());
            }
            return Err(self.format_package_cycle(&key));
        }
        self.loading_stack.push(key.clone());

        let own_manifest = find_enclosing_manifest(dir)?;
        let active_manifest = own_manifest.as_ref().or(manifest);

        let mut files: Vec<PathBuf> = Vec::new();
        let entries = fs::read_dir(dir)
            .map_err(|e| format!("failed to list package `{}`: {}", dir.display(), e))?;
        for entry in entries {
            let entry = entry.map_err(|e| e.to_string())?;
            let p = entry.path();
            if is_package_source_file(&p) {
                let is_test_file = is_test_source_file(&p);
                if is_test_file && mode != LoadMode::Test {
                    continue;
                }
                files.push(p);
            }
        }
        // Sort production files before `*_test.taut` files for deterministic order.
        files.sort_by(|a, b| {
            let at = is_test_source_file(a);
            let bt = is_test_source_file(b);
            at.cmp(&bt).then_with(|| a.cmp(b))
        });

        if files.is_empty() {
            self.loading.remove(&key);
            self.loading_stack.pop();
            return Err(format!("no `.taut` files found in package `{}`", dir.display()));
        }

        let pkg_id = self.alloc_package_id();
        let stem = dir
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("")
            .to_string();
        let res = self.load_package_files(dir, &files, pkg_id, &stem, mode, active_manifest, is_root);
        self.loading.remove(&key);
        self.loading_stack.pop();
        let exp = res?;
        self.visited.insert(key, exp.clone());
        Ok(exp)
    }

    /// Standalone single-file CLI script entrypoint (e.g. `taut run examples/hello.taut`).
    /// Never invoked by `import` — all imports strictly target directory packages (D-26).
    pub(super) fn load_single_file(
        &mut self,
        file: &Path,
        mode: LoadMode,
        manifest: Option<&TautManifest>,
        is_root: bool,
    ) -> Result<PackageExports, String> {
        let key = PackageKey::Script(file.to_path_buf());
        if let Some(exp) = self.visited.get(&key) {
            return Ok(exp.clone());
        }
        if !self.loading.insert(key.clone()) {
            if self.loading_stack.last() == Some(&key) {
                return Ok(PackageExports::default());
            }
            return Err(self.format_package_cycle(&key));
        }
        self.loading_stack.push(key.clone());
        let own_manifest = find_enclosing_manifest(file)?;
        let active_manifest = own_manifest.as_ref().or(manifest);
        let parent = file.parent().unwrap_or_else(|| Path::new("."));
        let pkg_id = self.alloc_package_id();
        let stem = source_file_stem(file);
        let res = self.load_package_files(
            parent,
            &[file.to_path_buf()],
            pkg_id,
            &stem,
            mode,
            active_manifest,
            is_root,
        );
        self.loading.remove(&key);
        self.loading_stack.pop();
        let exp = res?;
        self.visited.insert(key, exp.clone());
        Ok(exp)
    }

    fn pkg_root_id_for(&mut self, dir: &Path, manifest: Option<&TautManifest>) -> u32 {
        let root_path = {
            let mut found = None;
            let mut cur: Option<&Path> = Some(dir);
            while let Some(c) = cur {
                if c.file_name().and_then(|s| s.to_str()) == Some("std") && is_valid_std_dir(c) {
                    found = Some(c.to_path_buf());
                    break;
                }
                if c.join("taut.toml").is_file() {
                    found = Some(c.to_path_buf());
                    break;
                }
                cur = c.parent();
            }
            found
                .or_else(|| manifest.map(|m| m.root_dir.clone()))
                .unwrap_or_else(|| dir.to_path_buf())
        };
        let canon = fs::canonicalize(&root_path).unwrap_or(root_path);
        let next_id = self.pkg_root_ids.len() as u32 + 1;
        *self.pkg_root_ids.entry(canon).or_insert(next_id)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn load_package_files(
        &mut self,
        pkg_dir: &Path,
        files: &[PathBuf],
        pkg_id: u32,
        stem: &str,
        mode: LoadMode,
        manifest: Option<&TautManifest>,
        is_root: bool,
    ) -> Result<PackageExports, String> {
        let pkg_root_id = self.pkg_root_id_for(pkg_dir, manifest);

        // Phase 1: parse every `.taut` / `.taut.md` file in this directory package.
        // All files in the same directory share one package namespace (Go-style D-26).
        // Allocate deterministic `file_id`s sequentially up front, then lex+parse in parallel
        // across up to 8 threads via `std::thread::scope` while preserving 100% deterministic
        // item order, `file_id`s, spans, and error reporting order.
        struct ParsedFile {
            file_id: u32,
            path: PathBuf,
            is_test: bool,
            has_target_attrs: bool,
            imports: Vec<(String, Option<String>, ImportKind, Span, bool)>,
            items: Vec<Item>,
        }
        struct ParseTask {
            file_id: u32,
            canon: PathBuf,
            is_test: bool,
            overlay: Option<String>,
        }
        let mut parse_tasks: Vec<ParseTask> = Vec::with_capacity(files.len());
        for fpath in files {
            let canon = fs::canonicalize(fpath).unwrap_or_else(|_| fpath.to_path_buf());
            if !self.loaded_files.insert(canon.clone()) {
                continue;
            }
            let file_id = self.source_files.len() as u32;
            self.source_files.push(canon.to_string_lossy().into_owned());
            self.file_packages.push(pkg_id);
            self.file_pkg_roots.push(pkg_root_id);
            self.file_visibility.push(FileVisibility {
                own_pkg_id: pkg_id,
                ..Default::default()
            });
            let is_test = is_test_source_file(&canon);
            if is_test {
                self.test_file_ids.push(file_id);
            }
            let overlay = self.file_overlays.get(&canon).cloned();
            parse_tasks.push(ParseTask {
                file_id,
                canon,
                is_test,
                overlay,
            });
        }
        let use_ast_cache = !self.file_overlays.is_empty();
        let parse_one = |task: &ParseTask| -> Result<ParsedFile, String> {
            let raw_src = if let Some(ref ov) = task.overlay {
                ov.clone()
            } else {
                fs::read_to_string(&task.canon)
                    .map_err(|e| format!("failed to read `{}`: {}", task.canon.display(), e))?
            };
            let src = if taut_syntax::literate::is_markdown_path(&task.canon) {
                taut_syntax::literate::extract_literate_taut(&raw_src)
            } else {
                raw_src
            };
            let mut prog = parse_with_file_id_cached(&src, task.file_id, use_ast_cache)
                .map_err(|e| format!("{}: {}", task.canon.display(), e))?;
            drop(src);
            taut_syntax::eval_cfg_attrs_checked(&mut prog)
                .map_err(|e| format!("{}: {}", task.canon.display(), e))?;
            let has_target_attrs = !prog.target_filtered_files.is_empty();

            let mut imports = Vec::new();
            let mut local_items = Vec::new();
            for item in prog.items {
                match item {
                    Item::Import {
                        is_pub,
                        path,
                        alias,
                        kind,
                        span,
                    } => {
                        let k = kind.unwrap_or_else(|| ImportKind::FilePath(path.clone()));
                        imports.push((path, alias, k, span, is_pub));
                    }
                    Item::Fn(ref f) if f.is_test && mode != LoadMode::Test => {
                        // Production builds strip inline `test fn` declarations.
                    }
                    other => local_items.push(other),
                }
            }
            Ok(ParsedFile {
                file_id: task.file_id,
                path: task.canon.clone(),
                is_test: task.is_test,
                has_target_attrs,
                imports,
                items: local_items,
            })
        };

        let mut parsed_files: Vec<ParsedFile> = Vec::with_capacity(parse_tasks.len());
        let parallel_parse = parse_tasks.len() >= 2
            && std::env::var_os("TAUT_SERIAL_PARSE").is_none();
        if parallel_parse {
            let n_threads = std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(1)
                .clamp(1, 8)
                .min(parse_tasks.len());
            if n_threads > 1 {
                let next_idx = std::sync::atomic::AtomicUsize::new(0);
                let slots: Vec<std::sync::Mutex<Option<Result<ParsedFile, String>>>> =
                    (0..parse_tasks.len())
                        .map(|_| std::sync::Mutex::new(None))
                        .collect();
                let tasks_ref = &parse_tasks;
                let slots_ref = &slots;
                let parse_ref = &parse_one;
                let parent_target = taut_syntax::active_target_cfg();
                std::thread::scope(|s| {
                    for _ in 0..n_threads {
                        let next_ref = &next_idx;
                        let worker_target = parent_target.clone();
                        std::thread::Builder::new()
                            .stack_size(8 * 1024 * 1024)
                            .spawn_scoped(s, move || {
                                taut_syntax::set_active_target_cfg(Some(worker_target));
                                loop {
                                    let idx = next_ref
                                        .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                    if idx >= tasks_ref.len() {
                                        break;
                                    }
                                    let res = parse_ref(&tasks_ref[idx]);
                                    *slots_ref[idx].lock().unwrap() = Some(res);
                                }
                                taut_syntax::set_active_target_cfg(None);
                            })
                            .expect("spawn taut-pkg parser worker");
                    }
                });
                for slot in slots {
                    if let Some(res) = slot.into_inner().unwrap() {
                        parsed_files.push(res?);
                    }
                }
            } else {
                for task in &parse_tasks {
                    parsed_files.push(parse_one(task)?);
                }
            }
        } else {
            for task in &parse_tasks {
                parsed_files.push(parse_one(task)?);
            }
        }

        for pf in &parsed_files {
            if pf.has_target_attrs {
                self.target_filtered_files.insert(pf.file_id);
            }
        }
        // Phase 1a: expand self-contained package-local `comptime { ... }` item generators BEFORE
        // indexing `PackageExports` so cross-package callers see comptime-generated `pub` items.
        if parsed_files.iter().any(|pf| {
            pf.items
                .iter()
                .any(|it| matches!(it, Item::ComptimeBlock(_) | Item::MacroCall { .. }))
        }) {
            let pkg_ctx_items: Vec<Item> = parsed_files
                .iter()
                .flat_map(|pf| {
                    pf.items
                        .iter()
                        .filter(|it| !matches!(it, Item::ComptimeBlock(_) | Item::MacroCall { .. }))
                        .cloned()
                })
                .collect();
            for pf in &mut parsed_files {
                taut_syntax::expand_local_comptime_blocks(&mut pf.items, &pkg_ctx_items);
            }
        }

        // Phase 2: resolve & load all imported directory packages (always in Production mode).
        let mut file_bindings: Vec<LocalBindings> = Vec::with_capacity(parsed_files.len());
        let mut reexport_symbols: BTreeMap<String, (String, BTreeSet<u32>)> = BTreeMap::new();
        let mut reexport_attrs: BTreeMap<String, String> = BTreeMap::new();
        let mut reexport_pkgs: BTreeSet<u32> = BTreeSet::new();
        for pf in &parsed_files {
            let mut bindings = LocalBindings::default();
            let mut glob_pkgs: Vec<u32> = Vec::new();
            let mut glob_seen_syms: BTreeMap<String, (String, Vec<String>)> = BTreeMap::new();
            let mut direct_items: BTreeMap<String, Vec<u32>> = BTreeMap::new();
            let mut imported_namespaces: BTreeMap<String, (Vec<u32>, String)> = BTreeMap::new();

            for (raw_path, alias, kind, _span, is_pub_imp) in &pf.imports {
                let do_reexport = *is_pub_imp && !pf.is_test;
                match kind {
                    ImportKind::FilePath(rel) => {
                        let suggested = rel
                            .trim_start_matches("./")
                            .trim_start_matches("../")
                            .trim_end_matches(".taut")
                            .replace('/', ".");
                        return Err(format!(
                            "error[E0109]: string-path import `import \"{}\"` in `{}` is removed; use dotted directory-package import `import {}` (access via `pkg.sym`), `import {}.*`, or `import {}.{{Name}}`",
                            rel,
                            pf.path.display(),
                            suggested,
                            suggested,
                            suggested
                        ));
                    }
                    ImportKind::Package(segments) => {
                        let resolved = resolve_dotted_import(
                            &pf.path,
                            pkg_dir,
                            segments,
                            manifest,
                            &self.root_patches,
                            &self.workspace_members_map,
                            true,
                        )?;
                        match resolved {
                            ResolvedImportTarget::Dir(d) => {
                                let dep_exp = self
                                    .load_dir_package(&d, LoadMode::Production, manifest, false)?
                                    .effective_for_caller(pkg_root_id);
                                if do_reexport {
                                    reexport_pkgs.extend(&dep_exp.included_pkgs);
                                    for (orig, actual) in &dep_exp.pub_symbols {
                                        let entry = reexport_symbols
                                            .entry(orig.clone())
                                            .or_insert_with(|| (actual.clone(), BTreeSet::new()));
                                        entry.1.extend(dep_exp.pkgs_for_symbol(orig));
                                    }
                                    for (orig, canon) in &dep_exp.pub_attrs {
                                        reexport_attrs.insert(orig.clone(), canon.clone());
                                    }
                                }
                                let imp_path = segments.join(".");
                                let ns = alias
                                    .clone()
                                    .unwrap_or_else(|| segments.last().cloned().unwrap_or_default());
                                imported_namespaces.insert(
                                    ns.clone(),
                                    (dep_exp.included_pkgs_vec(), imp_path.clone()),
                                );
                                bindings.namespaces.insert(ns, dep_exp.clone());
                                if alias.is_none() && segments.len() > 1 {
                                    bindings.namespaces.insert(imp_path, dep_exp);
                                }
                            }
                            ResolvedImportTarget::ItemInDir { dir: d, item } => {
                                let dep_exp = self
                                    .load_dir_package(&d, LoadMode::Production, manifest, false)?
                                    .effective_for_caller(pkg_root_id);
                                let target_sym =
                                    resolve_imported_item(&dep_exp, &item, raw_path, &d)?;
                                let pkgs = dep_exp.pkgs_for_symbol(&item);
                                let local_name = alias.clone().unwrap_or_else(|| item.clone());
                                if do_reexport {
                                    reexport_pkgs.extend(&pkgs);
                                    let entry = reexport_symbols
                                        .entry(local_name.clone())
                                        .or_insert_with(|| (target_sym.clone(), BTreeSet::new()));
                                    entry.1.extend(&pkgs);
                                    if let Some(canon_attr) = dep_exp.pub_attrs.get(&item) {
                                        reexport_attrs
                                            .insert(local_name.clone(), canon_attr.clone());
                                    }
                                }
                                if let Some(canon_attr) = dep_exp.pub_attrs.get(&item) {
                                    bindings
                                        .direct_attrs
                                        .insert(local_name.clone(), canon_attr.clone());
                                }
                                if local_name != target_sym {
                                    bindings
                                        .direct_aliases
                                        .insert(local_name, (target_sym, pkgs));
                                } else {
                                    extend_direct_items(&mut direct_items, &target_sym, &pkgs);
                                }
                            }
                        }
                    }
                    ImportKind::Glob(segments) => {
                        let resolved = resolve_dotted_import(
                            &pf.path,
                            pkg_dir,
                            segments,
                            manifest,
                            &self.root_patches,
                            &self.workspace_members_map,
                            false,
                        )?;
                        let dep_exp = match resolved {
                            ResolvedImportTarget::Dir(d) => self
                                .load_dir_package(&d, LoadMode::Production, manifest, false)?
                                .effective_for_caller(pkg_root_id),
                            ResolvedImportTarget::ItemInDir { .. } => {
                                return Err(format!(
                                    "wildcard import `{}.*` must target a directory package",
                                    segments.join(".")
                                ));
                            }
                        };
                        if do_reexport {
                            reexport_pkgs.extend(&dep_exp.included_pkgs);
                            for (orig, actual) in &dep_exp.pub_symbols {
                                let entry = reexport_symbols
                                    .entry(orig.clone())
                                    .or_insert_with(|| (actual.clone(), BTreeSet::new()));
                                entry.1.extend(dep_exp.pkgs_for_symbol(orig));
                            }
                            for (orig, canon) in &dep_exp.pub_attrs {
                                reexport_attrs.insert(orig.clone(), canon.clone());
                            }
                        }
                        for pid in dep_exp.included_pkgs_vec() {
                            if !glob_pkgs.contains(&pid) {
                                glob_pkgs.push(pid);
                            }
                        }
                        for (orig, actual) in &dep_exp.pub_symbols {
                            if let Some((prev_actual, prev_stems)) = glob_seen_syms.get_mut(orig) {
                                if prev_actual != actual {
                                    if !prev_stems.contains(&dep_exp.stem) {
                                        prev_stems.push(dep_exp.stem.clone());
                                    }
                                    prev_stems.sort();
                                    bindings.direct_aliases.remove(orig);
                                    bindings
                                        .ambiguous_locals
                                        .insert(orig.clone(), prev_stems.clone());
                                    continue;
                                }
                            } else {
                                glob_seen_syms.insert(
                                    orig.clone(),
                                    (actual.clone(), vec![dep_exp.stem.clone()]),
                                );
                            }
                            if orig != actual {
                                bindings.direct_aliases.insert(
                                    orig.clone(),
                                    (actual.clone(), dep_exp.pkgs_for_symbol(orig)),
                                );
                            }
                        }
                        for (orig, canon) in &dep_exp.pub_attrs {
                            bindings.direct_attrs.insert(orig.clone(), canon.clone());
                        }
                    }
                    ImportKind::Selective { segments, names } => {
                        let resolved = resolve_dotted_import(
                            &pf.path,
                            pkg_dir,
                            segments,
                            manifest,
                            &self.root_patches,
                            &self.workspace_members_map,
                            false,
                        )?;
                        let (dep_dir, dep_exp) = match resolved {
                            ResolvedImportTarget::Dir(d) => {
                                let exp = self
                                    .load_dir_package(&d, LoadMode::Production, manifest, false)?
                                    .effective_for_caller(pkg_root_id);
                                (d, exp)
                            }
                            ResolvedImportTarget::ItemInDir { .. } => {
                                return Err(format!(
                                    "selective import `{}.{{...}}` must target a directory package",
                                    segments.join(".")
                                ));
                            }
                        };
                        for named in names {
                            let target_sym =
                                resolve_imported_item(&dep_exp, &named.name, raw_path, &dep_dir)?;
                            let pkgs = dep_exp.pkgs_for_symbol(&named.name);
                            let local_name = named
                                .alias
                                .clone()
                                .unwrap_or_else(|| named.name.clone());
                            if do_reexport {
                                reexport_pkgs.extend(&pkgs);
                                let entry = reexport_symbols
                                    .entry(local_name.clone())
                                    .or_insert_with(|| (target_sym.clone(), BTreeSet::new()));
                                entry.1.extend(&pkgs);
                                if let Some(canon_attr) = dep_exp.pub_attrs.get(&named.name) {
                                    reexport_attrs.insert(local_name.clone(), canon_attr.clone());
                                }
                            }
                            if let Some(canon_attr) = dep_exp.pub_attrs.get(&named.name) {
                                bindings
                                    .direct_attrs
                                    .insert(local_name.clone(), canon_attr.clone());
                            }
                            if local_name != target_sym {
                                bindings
                                    .direct_aliases
                                    .insert(local_name, (target_sym, pkgs));
                            } else {
                                extend_direct_items(&mut direct_items, &target_sym, &pkgs);
                            }
                        }
                    }
                }
            }
            if let Some(vis) = self.file_visibility.get_mut(pf.file_id as usize) {
                vis.glob_pkgs = glob_pkgs;
                vis.direct_items = direct_items;
                vis.imported_namespaces = imported_namespaces;
            }
            file_bindings.push(bindings);
        }

        // Phase 3: check cross-package function/const/type-alias collisions against already-loaded
        // directory packages.
        // - All files inside THIS directory share one package namespace (Go-style D-26): same-package
        //   private helpers are shared directly across files, and intra-package duplicates fail closed
        //   with `E0202` in `taut-verify`.
        // - Complementary cross-package overloads (e.g. `abs(Int)` in `std.core` + `abs(Float)` in
        //   `std.math`) have disjoint erased signatures and merge cleanly without mangling.
        // - Distinct packages defining the SAME `(fn_name, canonical_erased_param_sig)` (or colliding
        //   with a `const`) are isolated under `__p{pkg_id}__{name}`.
        let mut pkg_renames: BTreeMap<String, String> = BTreeMap::new();
        let mut exports = PackageExports {
            package_id: pkg_id,
            pkg_root_id,
            included_pkgs: BTreeSet::from([pkg_id]),
            stem: stem.to_string(),
            pub_symbols: BTreeMap::new(),
            pkg_symbols: BTreeMap::new(),
            pub_symbol_pkgs: BTreeMap::new(),
            all_symbols: BTreeSet::new(),
            pub_attrs: BTreeMap::new(),
            pkg_attrs: BTreeMap::new(),
            all_attrs: BTreeSet::new(),
        };
        let mut pkg_local_attrs: BTreeMap<String, String> = BTreeMap::new();

        // Snapshot type aliases visible to this package (with namespace-rewritten base types)
        // so `canonical_fn_sig` matches `taut-verify`'s post-rewrite `overload_sig_key` exactly.
        let mut pkg_type_aliases = self.global_type_aliases.clone();
        for (pf, bindings) in parsed_files.iter().zip(file_bindings.iter()) {
            for item in &pf.items {
                if let Item::TypeAlias(t) = item {
                    let mut ta = t.clone();
                    let mut dummy_vis = FileVisibility::default();
                    rewrite_type_bindings(&mut ta.base, bindings, &mut dummy_vis);
                    pkg_type_aliases.insert(ta.name.clone(), ta);
                }
            }
        }
        let canonical_fn_sig = |f: &FnDecl, bindings: &LocalBindings| -> String {
            let mut params = f.params.clone();
            let mut dummy_vis = FileVisibility::default();
            for p in &mut params {
                rewrite_type_bindings(&mut p.ty, bindings, &mut dummy_vis);
            }
            overload_sig_key(&params, &f.type_params, &pkg_type_aliases)
        };

        let mut colliding_fn_names: BTreeSet<String> = BTreeSet::new();
        for (pf, bindings) in parsed_files.iter().zip(file_bindings.iter()) {
            for item in &pf.items {
                if let Item::Fn(f) = item {
                    if !is_root && f.name == "main" {
                        colliding_fn_names.insert(f.name.clone());
                    } else if f.name != "main"
                        && !f.is_test
                        && !f.attrs.iter().any(|a| {
                            a.name == "ffi.export" || a.name.ends_with(".export")
                        })
                    {
                        let sig = canonical_fn_sig(f, bindings);
                        let collides_const = self.global_const_names.contains(&f.name);
                        let collides_extern = self.global_extern_names.contains(&f.name);
                        let collides_fn = self
                            .global_fn_sigs
                            .get(&f.name)
                            .is_some_and(|sigs| sigs.contains(&sig));
                        if collides_const || collides_extern || collides_fn {
                            colliding_fn_names.insert(f.name.clone());
                        }
                    }
                }
            }
        }

        let mut newly_claimed_fns: Vec<(String, String)> = Vec::new();
        let mut newly_claimed_consts: Vec<String> = Vec::new();
        let mut newly_claimed_externs: Vec<String> = Vec::new();
        let mut newly_claimed_type_aliases: Vec<(String, TypeAliasDecl)> = Vec::new();
        let mut newly_claimed_types: Vec<String> = Vec::new();

        for (pf, bindings) in parsed_files.iter().zip(file_bindings.iter()) {
            for item in &pf.items {
                match item {
                    Item::Fn(f) => {
                        exports.all_symbols.insert(f.name.clone());
                        let actual = if colliding_fn_names.contains(&f.name) {
                            let mangled = format!("__p{}__{}", pkg_id, f.name);
                            pkg_renames.insert(f.name.clone(), mangled.clone());
                            mangled
                        } else {
                            f.name.clone()
                        };
                        let sig = canonical_fn_sig(f, bindings);
                        newly_claimed_fns.push((actual.clone(), sig));
                        if f.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(f.name.clone(), actual);
                            exports
                                .pub_symbol_pkgs
                                .entry(f.name.clone())
                                .or_default()
                                .insert(pkg_id);
                        } else if f.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(f.name.clone(), actual);
                            exports
                                .pub_symbol_pkgs
                                .entry(f.name.clone())
                                .or_default()
                                .insert(pkg_id);
                        }
                        for attr in &f.attrs {
                            if attr.name == "gpu.specialize" || attr.name.ends_with(".specialize") {
                                for arg in &attr.args {
                                    if let Some(spec_name) = &arg.key {
                                        exports.all_symbols.insert(spec_name.clone());
                                        if f.is_pub && !pf.is_test {
                                            exports
                                                .pub_symbols
                                                .insert(spec_name.clone(), spec_name.clone());
                                            exports
                                                .pub_symbol_pkgs
                                                .entry(spec_name.clone())
                                                .or_default()
                                                .insert(pkg_id);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    Item::Const(c) => {
                        exports.all_symbols.insert(c.name.clone());
                        let collides = self.global_const_names.contains(&c.name)
                            || self.global_fn_sigs.contains_key(&c.name);
                        let actual = if !is_root && collides {
                            let mangled = format!("__p{}__{}", pkg_id, c.name);
                            pkg_renames.insert(c.name.clone(), mangled.clone());
                            mangled
                        } else {
                            c.name.clone()
                        };
                        newly_claimed_consts.push(actual.clone());
                        if c.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(c.name.clone(), actual);
                            exports
                                .pub_symbol_pkgs
                                .entry(c.name.clone())
                                .or_default()
                                .insert(pkg_id);
                        } else if c.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(c.name.clone(), actual);
                            exports
                                .pub_symbol_pkgs
                                .entry(c.name.clone())
                                .or_default()
                                .insert(pkg_id);
                        }
                    }
                    Item::ExternFn(ef) => {
                        exports.all_symbols.insert(ef.name.clone());
                        let collides = self.global_fn_sigs.contains_key(&ef.name)
                            || self.global_const_names.contains(&ef.name)
                            || self.global_extern_names.contains(&ef.name);
                        let actual = if collides {
                            let mangled = format!("__p{}__{}", pkg_id, ef.name);
                            pkg_renames.insert(ef.name.clone(), mangled.clone());
                            mangled
                        } else {
                            ef.name.clone()
                        };
                        newly_claimed_externs.push(actual.clone());
                        if ef.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(ef.name.clone(), actual);
                            exports
                                .pub_symbol_pkgs
                                .entry(ef.name.clone())
                                .or_default()
                                .insert(pkg_id);
                        } else if ef.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(ef.name.clone(), actual);
                            exports
                                .pub_symbol_pkgs
                                .entry(ef.name.clone())
                                .or_default()
                                .insert(pkg_id);
                        }
                    }
                    Item::Record(r) => {
                        exports.all_symbols.insert(r.name.clone());
                        let actual = if self.global_type_names.contains(&r.name) {
                            let mangled = format!("__p{}__{}", pkg_id, r.name);
                            pkg_renames.insert(r.name.clone(), mangled.clone());
                            mangled
                        } else {
                            r.name.clone()
                        };
                        newly_claimed_types.push(actual.clone());
                        if r.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(r.name.clone(), actual);
                            exports
                                .pub_symbol_pkgs
                                .entry(r.name.clone())
                                .or_default()
                                .insert(pkg_id);
                        } else if r.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(r.name.clone(), actual);
                            exports
                                .pub_symbol_pkgs
                                .entry(r.name.clone())
                                .or_default()
                                .insert(pkg_id);
                        }
                    }
                    Item::Enum(e) => {
                        exports.all_symbols.insert(e.name.clone());
                        let actual = if self.global_type_names.contains(&e.name) {
                            let mangled = format!("__p{}__{}", pkg_id, e.name);
                            pkg_renames.insert(e.name.clone(), mangled.clone());
                            mangled
                        } else {
                            e.name.clone()
                        };
                        newly_claimed_types.push(actual.clone());
                        if e.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(e.name.clone(), actual.clone());
                            exports
                                .pub_symbol_pkgs
                                .entry(e.name.clone())
                                .or_default()
                                .insert(pkg_id);
                            for v in &e.variants {
                                let qual = format!("{}.{}", actual, v.name);
                                exports.all_symbols.insert(v.name.clone());
                                exports.pub_symbols.entry(v.name.clone()).or_insert(qual);
                                exports
                                    .pub_symbol_pkgs
                                    .entry(v.name.clone())
                                    .or_default()
                                    .insert(pkg_id);
                            }
                        } else if e.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(e.name.clone(), actual.clone());
                            exports
                                .pub_symbol_pkgs
                                .entry(e.name.clone())
                                .or_default()
                                .insert(pkg_id);
                            for v in &e.variants {
                                let qual = format!("{}.{}", actual, v.name);
                                exports.all_symbols.insert(v.name.clone());
                                exports.pkg_symbols.entry(v.name.clone()).or_insert(qual);
                                exports
                                    .pub_symbol_pkgs
                                    .entry(v.name.clone())
                                    .or_default()
                                    .insert(pkg_id);
                            }
                        }
                    }
                    Item::Bitfield(b) => {
                        exports.all_symbols.insert(b.name.clone());
                        let actual = if self.global_type_names.contains(&b.name) {
                            let mangled = format!("__p{}__{}", pkg_id, b.name);
                            pkg_renames.insert(b.name.clone(), mangled.clone());
                            mangled
                        } else {
                            b.name.clone()
                        };
                        newly_claimed_types.push(actual.clone());
                        if b.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(b.name.clone(), actual);
                            exports
                                .pub_symbol_pkgs
                                .entry(b.name.clone())
                                .or_default()
                                .insert(pkg_id);
                        } else if b.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(b.name.clone(), actual);
                            exports
                                .pub_symbol_pkgs
                                .entry(b.name.clone())
                                .or_default()
                                .insert(pkg_id);
                        }
                    }
                    Item::Union(u) => {
                        exports.all_symbols.insert(u.name.clone());
                        let actual = if self.global_type_names.contains(&u.name) {
                            let mangled = format!("__p{}__{}", pkg_id, u.name);
                            pkg_renames.insert(u.name.clone(), mangled.clone());
                            mangled
                        } else {
                            u.name.clone()
                        };
                        newly_claimed_types.push(actual.clone());
                        if u.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(u.name.clone(), actual);
                            exports
                                .pub_symbol_pkgs
                                .entry(u.name.clone())
                                .or_default()
                                .insert(pkg_id);
                        } else if u.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(u.name.clone(), actual);
                            exports
                                .pub_symbol_pkgs
                                .entry(u.name.clone())
                                .or_default()
                                .insert(pkg_id);
                        }
                    }
                    Item::TypeAlias(t) => {
                        exports.all_symbols.insert(t.name.clone());
                        let actual = if self.global_type_alias_names.contains(&t.name)
                            || self.global_type_names.contains(&t.name)
                        {
                            let mangled = format!("__p{}__{}", pkg_id, t.name);
                            pkg_renames.insert(t.name.clone(), mangled.clone());
                            mangled
                        } else {
                            t.name.clone()
                        };
                        let mut ta_reg = t.clone();
                        ta_reg.name = actual.clone();
                        newly_claimed_type_aliases.push((actual.clone(), ta_reg));
                        newly_claimed_types.push(actual.clone());
                        if t.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(t.name.clone(), actual);
                            exports
                                .pub_symbol_pkgs
                                .entry(t.name.clone())
                                .or_default()
                                .insert(pkg_id);
                        } else if t.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(t.name.clone(), actual);
                            exports
                                .pub_symbol_pkgs
                                .entry(t.name.clone())
                                .or_default()
                                .insert(pkg_id);
                        }
                    }
                    Item::Interface(i) => {
                        exports.all_symbols.insert(i.name.clone());
                        let actual = if self.global_type_names.contains(&i.name) {
                            let mangled = format!("__p{}__{}", pkg_id, i.name);
                            pkg_renames.insert(i.name.clone(), mangled.clone());
                            mangled
                        } else {
                            i.name.clone()
                        };
                        newly_claimed_types.push(actual.clone());
                        if i.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(i.name.clone(), actual);
                            exports
                                .pub_symbol_pkgs
                                .entry(i.name.clone())
                                .or_default()
                                .insert(pkg_id);
                        } else if i.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(i.name.clone(), actual);
                            exports
                                .pub_symbol_pkgs
                                .entry(i.name.clone())
                                .or_default()
                                .insert(pkg_id);
                        }
                    }
                    Item::Macro(m) => {
                        exports.all_symbols.insert(m.name.clone());
                        if m.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(m.name.clone(), m.name.clone());
                            exports
                                .pub_symbol_pkgs
                                .entry(m.name.clone())
                                .or_default()
                                .insert(pkg_id);
                        } else if m.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(m.name.clone(), m.name.clone());
                            exports
                                .pub_symbol_pkgs
                                .entry(m.name.clone())
                                .or_default()
                                .insert(pkg_id);
                        }
                    }
                    Item::AttrDecl(a) => {
                        let orig = a.name.clone();
                        let canon = canonical_attr_id(a, &pf.path, manifest);
                        pkg_local_attrs.insert(orig.clone(), canon.clone());
                        exports.all_symbols.insert(orig.clone());
                        exports.all_attrs.insert(orig.clone());
                        if a.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(orig.clone(), canon.clone());
                            exports.pub_attrs.insert(orig.clone(), canon.clone());
                            exports.pub_symbol_pkgs.entry(orig).or_default().insert(pkg_id);
                        } else if a.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(orig.clone(), canon.clone());
                            exports.pkg_attrs.insert(orig.clone(), canon.clone());
                            exports.pub_symbol_pkgs.entry(orig).or_default().insert(pkg_id);
                        }
                    }
                    _ => {}
                }
            }
        }

        for (fname, sig) in newly_claimed_fns {
            self.global_fn_sigs.entry(fname).or_default().insert(sig);
        }
        for cname in newly_claimed_consts {
            self.global_const_names.insert(cname);
        }
        for ename in newly_claimed_externs {
            self.global_extern_names.insert(ename);
        }
        for (tname, ta) in newly_claimed_type_aliases {
            self.global_type_alias_names.insert(tname.clone());
            self.global_type_aliases.insert(tname, ta);
        }
        for tn in newly_claimed_types {
            self.global_type_names.insert(tn);
        }

        // Merge `pub import` re-exports into this package's public exports (local items win on conflict).
        exports.included_pkgs.extend(reexport_pkgs);
        for (sym, (actual, pkgs)) in reexport_symbols {
            exports.all_symbols.insert(sym.clone());
            exports.pub_symbols.entry(sym.clone()).or_insert(actual);
            exports
                .pub_symbol_pkgs
                .entry(sym)
                .or_default()
                .extend(pkgs);
        }
        for (attr_name, canon) in reexport_attrs {
            exports.all_attrs.insert(attr_name.clone());
            exports.pub_attrs.entry(attr_name).or_insert(canon);
        }

        // Phase 4: rewrite namespace qualifiers & cross-package collision aliases inside each file's items.
        for (mut pf, mut bindings) in parsed_files.into_iter().zip(file_bindings.into_iter()) {
            for (orig, mangled) in &pkg_renames {
                for ns_exp in bindings.namespaces.values_mut() {
                    if ns_exp.included_pkgs.contains(&pkg_id) {
                        if let Some(actual) = ns_exp.pub_symbols.get_mut(orig)
                            && actual == orig
                        {
                            *actual = mangled.clone();
                        }
                        if let Some(actual) = ns_exp.pkg_symbols.get_mut(orig)
                            && actual == orig
                        {
                            *actual = mangled.clone();
                        }
                    }
                }
                for (mapped, pkgs) in bindings.direct_aliases.values_mut() {
                    if pkgs.contains(&pkg_id) && mapped == orig {
                        *mapped = mangled.clone();
                    }
                }
                bindings
                    .direct_aliases
                    .insert(orig.clone(), (mangled.clone(), Vec::new()));
            }
            for (orig, canon) in &pkg_local_attrs {
                bindings
                    .direct_attrs
                    .entry(orig.clone())
                    .or_insert_with(|| canon.clone());
            }
            let vis = &mut self.file_visibility[pf.file_id as usize];
            for item in &mut pf.items {
                if let Item::AttrDecl(a) = item {
                    let canon = canonical_attr_id(a, &pf.path, manifest);
                    a.canonical_name = Some(canon.clone());
                    a.name = canon;
                } else if let Item::Fn(f) = item {
                    if let Some(mangled) = pkg_renames.get(&f.name) {
                        f.name = mangled.clone();
                    }
                } else if let Item::ExternFn(ef) = item {
                    if let Some(mangled) = pkg_renames.get(&ef.name) {
                        if ef.c_symbol.is_none() {
                            ef.c_symbol = Some(ef.name.clone());
                        }
                        ef.name = mangled.clone();
                    }
                } else if let Item::Const(c) = item {
                    if let Some(mangled) = pkg_renames.get(&c.name) {
                        c.name = mangled.clone();
                    }
                } else if let Item::TypeAlias(t) = item {
                    if let Some(mangled) = pkg_renames.get(&t.name) {
                        t.name = mangled.clone();
                    }
                } else if let Item::Record(r) = item {
                    if let Some(mangled) = pkg_renames.get(&r.name) {
                        r.name = mangled.clone();
                    }
                } else if let Item::Enum(e) = item {
                    if let Some(mangled) = pkg_renames.get(&e.name) {
                        e.name = mangled.clone();
                    }
                } else if let Item::Union(u) = item {
                    if let Some(mangled) = pkg_renames.get(&u.name) {
                        u.name = mangled.clone();
                    }
                } else if let Item::Bitfield(b) = item {
                    if let Some(mangled) = pkg_renames.get(&b.name) {
                        b.name = mangled.clone();
                    }
                } else if let Item::Interface(i) = item {
                    if let Some(mangled) = pkg_renames.get(&i.name) {
                        i.name = mangled.clone();
                    }
                }
                if !bindings.namespaces.is_empty()
                    || !bindings.direct_aliases.is_empty()
                    || !bindings.direct_attrs.is_empty()
                    || !bindings.ambiguous_locals.is_empty()
                {
                    rewrite_item_bindings(item, &bindings, vis, &mut self.attr_diagnostics);
                }
            }
            self.out_items.extend(pf.items);
        }

        Ok(exports)
    }
}

pub(super) fn extend_direct_items(
    direct_items: &mut BTreeMap<String, Vec<u32>>,
    sym: &str,
    pkgs: &[u32],
) {
    let entry = direct_items.entry(sym.to_string()).or_default();
    for &p in pkgs {
        if !entry.contains(&p) {
            entry.push(p);
        }
    }
}

pub(super) fn resolve_imported_item(
    dep_exp: &PackageExports,
    item_name: &str,
    import_path: &str,
    dep_dir: &Path,
) -> Result<String, String> {
    if let Some(actual) = dep_exp.pub_symbols.get(item_name) {
        return Ok(actual.clone());
    }
    if dep_exp.pkg_symbols.contains_key(item_name) {
        return Err(format!(
            "error[E0105]: cannot import package-private (`pub(pkg)`) item `{}` from `{}` outside its package root",
            item_name, import_path
        ));
    }
    if dep_exp.all_symbols.contains(item_name) {
        return Err(format!(
            "error[E0105]: cannot import private item `{}` from `{}` (mark it `pub` to export)",
            item_name, import_path
        ));
    }
    let as_file = dep_dir.join(format!("{}.taut", item_name));
    let as_lit_md = dep_dir.join(format!("{}.taut.md", item_name));
    if as_file.is_file() || as_lit_md.is_file() {
        let parent_imp = import_path
            .rsplit_once('.')
            .map(|(p, _)| p)
            .unwrap_or(import_path);
        return Err(format!(
            "error[E0110]: file-level import `{}` is not supported under directory-as-package semantics (D-26); import the directory package `{}` instead (or move `{}` into its own subdirectory `{}/`)",
            import_path,
            parent_imp,
            as_file
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or(item_name),
            item_name
        ));
    }
    Err(format!(
        "error[E0106]: item `{}` not found in package `{}`",
        item_name, import_path
    ))
}

pub(super) fn is_valid_std_dir(p: &Path) -> bool {
    p.is_dir() && p.join("core").is_dir()
}

pub(super) fn find_std_root(start: &Path) -> Option<PathBuf> {
    // 1. Explicit environment override (`TAUT_STD_DIR` or `TAUT_HOME/std`)
    if let Some(env_dir) = std::env::var_os("TAUT_STD_DIR") {
        let cand = PathBuf::from(env_dir);
        if is_valid_std_dir(&cand) {
            return Some(cand);
        }
    }
    if let Some(home_dir) = std::env::var_os("TAUT_HOME") {
        let cand = PathBuf::from(home_dir).join("std");
        if is_valid_std_dir(&cand) {
            return Some(cand);
        }
    }
    // 2. Local project / workspace ancestor walk & CWD
    let base = if start.is_file() {
        start.parent().unwrap_or_else(|| Path::new("."))
    } else {
        start
    };
    let mut cur = fs::canonicalize(base).unwrap_or_else(|_| base.to_path_buf());
    for _ in 0..12 {
        let cand = cur.join("std");
        if is_valid_std_dir(&cand) {
            return Some(cand);
        }
        if !cur.pop() {
            break;
        }
    }
    if let Ok(cwd) = std::env::current_dir() {
        let cand = cwd.join("std");
        if is_valid_std_dir(&cand) {
            return Some(cand);
        }
    }
    // 3. Installed release / package-manager layout relative to `taut` binary
    if let Ok(exe) = std::env::current_exe() {
        let resolved_exe = fs::canonicalize(&exe).unwrap_or(exe);
        if let Some(exe_dir) = resolved_exe.parent() {
            let mut rel_candidates = vec![exe_dir.join("std")];
            if let Some(prefix) = exe_dir.parent() {
                rel_candidates.push(prefix.join("std"));
                rel_candidates.push(prefix.join("share").join("taut").join("std"));
                rel_candidates.push(prefix.join("lib").join("taut").join("std"));
            }
            for cand in rel_candidates {
                if is_valid_std_dir(&cand) {
                    return Some(cand);
                }
            }
        }
    }
    // 4. Compile-time fallback to workspace `std/` directory
    let repo_std = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .map(|r| r.join("std"));
    if let Some(s) = repo_std {
        if s.is_dir() {
            return Some(s);
        }
    }
    None
}

pub(super) fn find_packages_root(start: &Path) -> Option<PathBuf> {
    if let Some(std_root) = find_std_root(start) {
        if let Some(parent) = std_root.parent() {
            let pkgs = parent.join("packages");
            if pkgs.is_dir() {
                return Some(pkgs);
            }
        }
    }
    let repo_pkgs = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .map(|r| r.join("packages"));
    if let Some(p) = repo_pkgs {
        if p.is_dir() {
            return Some(p);
        }
    }
    None
}

pub(super) fn resolve_under_base(
    base: &Path,
    tail: &[String],
    allow_item_leaf: bool,
    allow_root_item_leaf: bool,
) -> Option<ResolvedImportTarget> {
    let mut p = base.to_path_buf();
    for seg in tail {
        p.push(seg);
    }
    // 1. Directory package match (containing at least one non-test `.taut` or `.taut.md` file)
    if p.is_dir() && dir_has_prod_tn_files(&p) {
        return Some(ResolvedImportTarget::Dir(
            fs::canonicalize(&p).unwrap_or(p),
        ));
    }
    // 2. Item-leaf match inside a directory package (e.g. `import std.text.contains` or `import mypkg.answer`)
    let min_tail_for_item = if allow_root_item_leaf { 1 } else { 2 };
    if allow_item_leaf && tail.len() >= min_tail_for_item {
        let item = tail.last()?.clone();
        let parent_tail = &tail[..tail.len() - 1];
        let mut parent_p = base.to_path_buf();
        for seg in parent_tail {
            parent_p.push(seg);
        }
        if parent_p.is_dir() && dir_has_prod_tn_files(&parent_p) {
            return Some(ResolvedImportTarget::ItemInDir {
                dir: fs::canonicalize(&parent_p).unwrap_or(parent_p),
                item,
            });
        }
    }
    None
}

fn check_file_import_hint(base: &Path, tail: &[String], segments: &[String]) -> Option<String> {
    if tail.is_empty() {
        return None;
    }
    let mut p = base.to_path_buf();
    for seg in tail {
        p.push(seg);
    }
    let as_file = p.with_extension("taut");
    let as_lit_md = PathBuf::from(format!("{}.taut.md", p.display()));
    if as_file.is_file() || as_lit_md.is_file() {
        let raw = segments.join(".");
        let parent_imp = if segments.len() > 1 {
            segments[..segments.len() - 1].join(".")
        } else {
            raw.clone()
        };
        let fname = tail.last().map(|s| s.as_str()).unwrap_or("");
        let actual_name = if as_file.is_file() {
            format!("{}.taut", fname)
        } else {
            format!("{}.taut.md", fname)
        };
        return Some(format!(
            "error[E0110]: file-level import `{}` is not supported under directory-as-package semantics (D-26); import the directory package `{}` instead (or move `{}` into its own subdirectory `{}/`)",
            raw, parent_imp, actual_name, fname
        ));
    }
    None
}

pub(super) fn dir_has_prod_tn_files(dir: &Path) -> bool {
    let Ok(rd) = fs::read_dir(dir) else {
        return false;
    };
    for e in rd.flatten() {
        let p = e.path();
        if is_package_source_file(&p) && !is_test_source_file(&p) {
            return true;
        }
    }
    false
}

pub(super) fn count_test_tn_files(dir: &Path) -> usize {
    let Ok(rd) = fs::read_dir(dir) else {
        return 0;
    };
    rd.flatten()
        .filter(|e| {
            let p = e.path();
            is_package_source_file(&p) && is_test_source_file(&p)
        })
        .count()
}

fn resolve_or_fetch_dep_dir(
    base_dir: &Path,
    dep_name: &str,
    spec: &DepSpec,
) -> Result<Option<PathBuf>, String> {
    if let Some(sd) = spec.subdir.as_deref() {
        validate_safe_subdir(sd)?;
    }
    if spec.path.is_empty() && spec.git.is_some() {
        if let Some(existing) = resolve_dep_dir(base_dir, dep_name, spec)
            && existing.is_dir()
        {
            return Ok(Some(existing));
        }
        let fetched = ensure_git_dep_cached(base_dir, dep_name, spec, is_taut_offline())?;
        return Ok(Some(fetched));
    }
    Ok(resolve_dep_dir(base_dir, dep_name, spec))
}

pub(super) fn resolve_dotted_import(
    current_file: &Path,
    pkg_dir: &Path,
    segments: &[String],
    manifest: Option<&TautManifest>,
    root_patches: &BTreeMap<String, (PathBuf, DepSpec)>,
    workspace_members: &BTreeMap<String, PathBuf>,
    allow_item_leaf: bool,
) -> Result<ResolvedImportTarget, String> {
    if segments.is_empty() {
        return Err("empty import path".into());
    }
    let root_seg = &segments[0];
    let tail = &segments[1..];
    let mut file_hint: Option<String> = None;

    // 1. Standard library: `std.<rest>`
    if root_seg == "std" {
        if let Some(std_root) = find_std_root(current_file) {
            if let Some(res) = resolve_under_base(&std_root, tail, allow_item_leaf, false) {
                return Ok(res);
            }
            file_hint = file_hint.or_else(|| check_file_import_hint(&std_root, tail, segments));
        }
    }

    // 1b. Root/workspace `[patch.<dep>]` / `[patch]` override takes top priority across entire transitive graph
    if let Some((patch_root, patch_spec)) = root_patches.get(root_seg) {
        if let Some(dep_base) = resolve_or_fetch_dep_dir(patch_root, root_seg, patch_spec)? {
            let dep_canon = fs::canonicalize(&dep_base).unwrap_or(dep_base);
            if let Some(res) = resolve_under_base(&dep_canon, tail, allow_item_leaf, true) {
                return Ok(res);
            }
            file_hint = file_hint.or_else(|| check_file_import_hint(&dep_canon, tail, segments));
        }
    }

    // 2. Current module root from `taut.toml`: `<module_name>.<rest>` or root-relative `<subpkg>.<rest>`
    if let Some(m) = manifest {
        if !m.name.is_empty() && root_seg == &m.name {
            if let Some(res) = resolve_under_base(&m.root_dir, tail, allow_item_leaf, true) {
                return Ok(res);
            }
            file_hint = file_hint.or_else(|| check_file_import_hint(&m.root_dir, tail, segments));
        }
        if let Some(res) = resolve_under_base(&m.root_dir, segments, allow_item_leaf, false) {
            return Ok(res);
        }
        file_hint = file_hint.or_else(|| check_file_import_hint(&m.root_dir, segments, segments));
        // 3. Declared dependency in `taut.toml`: `<dep_name>.<rest>` (auto-fetching git deps on demand)
        if let Some(dep) = m.dependencies.get(root_seg) {
            if let Some(dep_base) = resolve_or_fetch_dep_dir(&m.root_dir, root_seg, dep)? {
                let dep_canon = fs::canonicalize(&dep_base).unwrap_or(dep_base);
                if let Some(res) = resolve_under_base(&dep_canon, tail, allow_item_leaf, true) {
                    return Ok(res);
                }
                file_hint =
                    file_hint.or_else(|| check_file_import_hint(&dep_canon, tail, segments));
            }
        }
    }

    // 3b. Workspace sibling package (declared in `[workspace] members = [...]`)
    if let Some(mem_dir) = workspace_members.get(root_seg) {
        let dep_canon = fs::canonicalize(mem_dir).unwrap_or_else(|_| mem_dir.clone());
        if let Some(res) = resolve_under_base(&dep_canon, tail, allow_item_leaf, true) {
            return Ok(res);
        }
        file_hint = file_hint.or_else(|| check_file_import_hint(&dep_canon, tail, segments));
    }

    // 3c. First-party relocated Tier-2 ecosystem packages sibling to `std/` (`packages/taut-*`, D-69)
    if root_seg.starts_with("taut_") {
        if let Some(pkgs_root) = find_packages_root(current_file) {
            let kebab = root_seg.replace('_', "-");
            let cand_dir = pkgs_root.join(&kebab);
            if cand_dir.is_dir() && cand_dir.join("taut.toml").is_file() {
                let dep_canon = fs::canonicalize(&cand_dir).unwrap_or(cand_dir);
                if let Some(res) = resolve_under_base(&dep_canon, tail, allow_item_leaf, true) {
                    return Ok(res);
                }
                file_hint =
                    file_hint.or_else(|| check_file_import_hint(&dep_canon, tail, segments));
            }
        }
    }

    // 4. Relative to current package directory (or parent directory)
    if let Some(res) = resolve_under_base(pkg_dir, segments, allow_item_leaf, false) {
        return Ok(res);
    }
    file_hint = file_hint.or_else(|| check_file_import_hint(pkg_dir, segments, segments));
    if let Some(parent) = pkg_dir.parent() {
        if let Some(res) = resolve_under_base(parent, segments, allow_item_leaf, false) {
            return Ok(res);
        }
        file_hint = file_hint.or_else(|| check_file_import_hint(parent, segments, segments));
    }

    if let Some(hint) = file_hint {
        return Err(hint);
    }
    Err(format!(
        "cannot resolve package import `{}` from `{}`",
        segments.join("."),
        current_file.display()
    ))
}
