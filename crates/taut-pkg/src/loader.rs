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
                PackageKey::Dir(d) | PackageKey::File(d) => d,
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
        format!("circular package dependency: {}", chain.join(" -> "))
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
            // Direct self-import of the currently loading directory (e.g. `std/proof` importing
            // `std.proof` from a sibling/test file) is a harmless no-op; multi-package cycles
            // (`A -> B -> A`) fail closed with the exact dependency chain.
            if self.loading_stack.last() == Some(&key) {
                return Ok(PackageExports::default());
            }
            return Err(self.format_package_cycle(&key));
        }
        self.loading_stack.push(key.clone());

        // Check if this directory has its own manifest (e.g. a dependency module root)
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
        // Sort production files before `*_test.taut` files for deterministic order!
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

    pub(super) fn load_single_file(
        &mut self,
        file: &Path,
        mode: LoadMode,
        manifest: Option<&TautManifest>,
        is_root: bool,
    ) -> Result<PackageExports, String> {
        let key = PackageKey::File(file.to_path_buf());
        if let Some(exp) = self.visited.get(&key) {
            return Ok(exp.clone());
        }
        if !self.loading.insert(key.clone()) {
            // Direct self-import of the currently loading directory (e.g. `std/proof` importing
            // `std.proof` from a sibling/test file) is a harmless no-op; multi-package cycles
            // (`A -> B -> A`) fail closed with the exact dependency chain.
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
        // Phase 1: parse all files in this package and collect imports + local items per file.
        struct ParsedFile {
            file_id: u32,
            path: PathBuf,
            is_test: bool,
            imports: Vec<(String, Option<String>, ImportKind, Span, bool)>,
            items: Vec<Item>,
        }
        let mut parsed_files = Vec::new();
        let mut preloaded_exports: Vec<PackageExports> = Vec::new();
        for fpath in files {
            let canon = fs::canonicalize(fpath).unwrap_or_else(|_| fpath.to_path_buf());
            if !self.loaded_files.insert(canon.clone()) {
                if let Some(prev) = self.visited.get(&PackageKey::File(canon.clone())) {
                    preloaded_exports.push(prev.clone());
                } else if let Some(prev) = self.file_exports.get(&canon) {
                    preloaded_exports.push(prev.clone());
                } else if let Some(parent) = canon.parent() {
                    if let Some(prev) = self.visited.get(&PackageKey::Dir(parent.to_path_buf())) {
                        preloaded_exports.push(prev.clone());
                    }
                }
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
            let raw_src = if let Some(ov) = self.file_overlays.get(&canon) {
                ov.clone()
            } else {
                fs::read_to_string(&canon)
                    .map_err(|e| format!("failed to read `{}`: {}", canon.display(), e))?
            };
            let src = if taut_syntax::literate::is_markdown_path(&canon) {
                taut_syntax::literate::extract_literate_taut(&raw_src)
            } else {
                raw_src
            };
            let prog = parse_with_file_id_cached(&src, file_id)
                .map_err(|e| format!("{}: {}", canon.display(), e))?;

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
                        // Production build strips inline `test fn` declarations!
                    }
                    other => local_items.push(other),
                }
            }
            parsed_files.push(ParsedFile {
                file_id,
                path: canon,
                is_test,
                imports,
                items: local_items,
            });
        }

        // Phase 1a: expand self-contained package-local `comptime { ... }` item generators BEFORE
        // indexing `PackageExports` so cross-module callers see comptime-generated `pub` items!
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

        // Phase 1b: pre-index sibling files within this directory package so `import sibling`
        // resolves directly to the sibling's exports without re-entering `load_single_file`.
        let mut sibling_file_exports: BTreeMap<PathBuf, PackageExports> = BTreeMap::new();
        let mut sibling_reexport_links: Vec<(PathBuf, String, PathBuf, String)> = Vec::new();
        if files.len() > 1 {
            for pf in &parsed_files {
                let mut sexp = PackageExports::default();
                sexp.pkg_root_id = pkg_root_id;
                sexp.stem = source_file_stem(&pf.path);
                sexp.source_file = Some(pf.path.clone());
                sexp.included_pkgs.insert(pkg_id);
                for item in &pf.items {
                    let (name, is_pub, is_pub_pkg) = match item {
                        Item::Fn(f) => (Some(f.name.as_str()), f.is_pub && !pf.is_test, f.is_pub_pkg && !pf.is_test),
                        Item::Const(c) => (Some(c.name.as_str()), c.is_pub && !pf.is_test, c.is_pub_pkg && !pf.is_test),
                        Item::ExternFn(ef) => (Some(ef.name.as_str()), ef.is_pub && !pf.is_test, ef.is_pub_pkg && !pf.is_test),
                        Item::Record(r) => (Some(r.name.as_str()), r.is_pub && !pf.is_test, r.is_pub_pkg && !pf.is_test),
                        Item::Enum(e) => (Some(e.name.as_str()), e.is_pub && !pf.is_test, e.is_pub_pkg && !pf.is_test),
                        Item::Bitfield(b) => (Some(b.name.as_str()), b.is_pub && !pf.is_test, b.is_pub_pkg && !pf.is_test),
                        Item::Union(u) => (Some(u.name.as_str()), u.is_pub && !pf.is_test, u.is_pub_pkg && !pf.is_test),
                        Item::TypeAlias(t) => (Some(t.name.as_str()), t.is_pub && !pf.is_test, t.is_pub_pkg && !pf.is_test),
                        Item::Interface(i) => (Some(i.name.as_str()), i.is_pub && !pf.is_test, i.is_pub_pkg && !pf.is_test),
                        Item::Macro(m) => (Some(m.name.as_str()), m.is_pub && !pf.is_test, m.is_pub_pkg && !pf.is_test),
                        Item::AttrDecl(a) => {
                            let canon = canonical_attr_id(a, &pf.path, manifest);
                            sexp.all_attrs.insert(a.name.clone());
                            if a.is_pub && !pf.is_test {
                                sexp.pub_attrs.insert(a.name.clone(), canon.clone());
                                sexp.pub_symbols.insert(a.name.clone(), canon);
                                sexp.pub_symbol_pkgs.entry(a.name.clone()).or_default().insert(pkg_id);
                            } else if a.is_pub_pkg && !pf.is_test {
                                sexp.pkg_attrs.insert(a.name.clone(), canon.clone());
                                sexp.pkg_symbols.insert(a.name.clone(), canon);
                                sexp.pub_symbol_pkgs.entry(a.name.clone()).or_default().insert(pkg_id);
                            }
                            (Some(a.name.as_str()), false, false)
                        }
                        _ => (None, false, false),
                    };
                    if let Some(nm) = name {
                        sexp.all_symbols.insert(nm.to_string());
                        if is_pub {
                            sexp.pub_symbols.insert(nm.to_string(), nm.to_string());
                            sexp.pub_symbol_pkgs.entry(nm.to_string()).or_default().insert(pkg_id);
                        } else if is_pub_pkg {
                            sexp.pkg_symbols.insert(nm.to_string(), nm.to_string());
                            sexp.pub_symbol_pkgs.entry(nm.to_string()).or_default().insert(pkg_id);
                        }
                    }
                    if let Item::Enum(e) = item {
                        if (e.is_pub || e.is_pub_pkg) && !pf.is_test {
                            for v in &e.variants {
                                let qual = format!("{}.{}", e.name, v.name);
                                sexp.all_symbols.insert(v.name.clone());
                                if e.is_pub {
                                    sexp.pub_symbols.entry(v.name.clone()).or_insert(qual);
                                    sexp.pub_symbol_pkgs.entry(v.name.clone()).or_default().insert(pkg_id);
                                } else {
                                    sexp.pkg_symbols.entry(v.name.clone()).or_insert(qual);
                                    sexp.pub_symbol_pkgs.entry(v.name.clone()).or_default().insert(pkg_id);
                                }
                            }
                        }
                    }
                }
                self.file_exports.insert(pf.path.clone(), sexp.clone());
                sibling_file_exports.insert(pf.path.clone(), sexp);
            }
            // Phase 1b: resolve every non-test file's `pub import` re-exports into both
            // `self.file_exports` and `sibling_file_exports` BEFORE Phase 2 resolves regular
            // imports, so any sibling or transitive dependency importing `pkg.facade_file` sees
            // all re-exported symbols and `pub attr`s regardless of file alphabetical order.
            for pf in &parsed_files {
                if pf.is_test || !pf.imports.iter().any(|(_, _, _, _, is_pub)| *is_pub) {
                    continue;
                }
                let mut f_pkgs = BTreeSet::new();
                let mut f_syms: BTreeMap<String, (String, BTreeSet<u32>)> = BTreeMap::new();
                let mut f_attrs: BTreeMap<String, String> = BTreeMap::new();
                for (raw_path, alias, kind, _span, is_pub_imp) in &pf.imports {
                    if !*is_pub_imp {
                        continue;
                    }
                    match kind {
                        ImportKind::Package(segments) => {
                            if let Ok(resolved) = resolve_dotted_import(
                                &pf.path,
                                pkg_dir,
                                segments,
                                manifest,
                                &self.root_patches,
                                &self.workspace_members_map,
                                true,
                            ) {
                                match resolved {
                                    ResolvedImportTarget::Dir(d) => {
                                        if let Ok(dep_exp) = self.load_dir_package(&d, LoadMode::Production, manifest, false) {
                                            f_pkgs.extend(&dep_exp.included_pkgs);
                                            for (orig, actual) in &dep_exp.pub_symbols {
                                                let entry = f_syms.entry(orig.clone()).or_insert_with(|| (actual.clone(), BTreeSet::new()));
                                                entry.1.extend(dep_exp.pkgs_for_symbol(orig));
                                            }
                                            for (orig, canon) in &dep_exp.pub_attrs {
                                                f_attrs.insert(orig.clone(), canon.clone());
                                            }
                                        }
                                    }
                                    ResolvedImportTarget::File(f) => {
                                        let is_sib = sibling_file_exports.contains_key(&f);
                                        let dep_opt = if let Some(sib) = sibling_file_exports.get(&f) {
                                            Some(sib.clone())
                                        } else {
                                            self.load_single_file(&f, LoadMode::Production, manifest, false).ok()
                                        };
                                        if let Some(dep_exp) = dep_opt {
                                            f_pkgs.extend(&dep_exp.included_pkgs);
                                            for (orig, actual) in &dep_exp.pub_symbols {
                                                if is_sib {
                                                    sibling_reexport_links.push((
                                                        pf.path.clone(),
                                                        orig.clone(),
                                                        f.clone(),
                                                        orig.clone(),
                                                    ));
                                                }
                                                let entry = f_syms.entry(orig.clone()).or_insert_with(|| (actual.clone(), BTreeSet::new()));
                                                entry.1.extend(dep_exp.pkgs_for_symbol(orig));
                                            }
                                            for (orig, canon) in &dep_exp.pub_attrs {
                                                f_attrs.insert(orig.clone(), canon.clone());
                                            }
                                        }
                                    }
                                    ResolvedImportTarget::ItemInDir { dir: d, item } => {
                                        if let Ok(dep_exp) = self.load_dir_package(&d, LoadMode::Production, manifest, false) {
                                            if let Ok(target_sym) = resolve_imported_item(&dep_exp, &item, raw_path) {
                                                let pkgs = dep_exp.pkgs_for_symbol(&item);
                                                let local_name = alias.clone().unwrap_or_else(|| item.clone());
                                                f_pkgs.extend(&pkgs);
                                                let entry = f_syms.entry(local_name.clone()).or_insert_with(|| (target_sym, BTreeSet::new()));
                                                entry.1.extend(&pkgs);
                                                if let Some(canon) = dep_exp.pub_attrs.get(&item) {
                                                    f_attrs.insert(local_name, canon.clone());
                                                }
                                            }
                                        }
                                    }
                                    ResolvedImportTarget::ItemInFile { file: f, item } => {
                                        let is_sib = sibling_file_exports.contains_key(&f);
                                        let dep_opt = if let Some(sib) = sibling_file_exports.get(&f) {
                                            Some(sib.clone())
                                        } else {
                                            self.load_single_file(&f, LoadMode::Production, manifest, false).ok()
                                        };
                                        if let Some(dep_exp) = dep_opt {
                                            if let Ok(target_sym) = resolve_imported_item(&dep_exp, &item, raw_path) {
                                                let pkgs = dep_exp.pkgs_for_symbol(&item);
                                                let local_name = alias.clone().unwrap_or_else(|| item.clone());
                                                if is_sib {
                                                    sibling_reexport_links.push((
                                                        pf.path.clone(),
                                                        local_name.clone(),
                                                        f.clone(),
                                                        item.clone(),
                                                    ));
                                                }
                                                f_pkgs.extend(&pkgs);
                                                let entry = f_syms.entry(local_name.clone()).or_insert_with(|| (target_sym, BTreeSet::new()));
                                                entry.1.extend(&pkgs);
                                                if let Some(canon) = dep_exp.pub_attrs.get(&item) {
                                                    f_attrs.insert(local_name, canon.clone());
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        ImportKind::Glob(segments) => {
                            if let Ok(resolved) = resolve_dotted_import(
                                &pf.path,
                                pkg_dir,
                                segments,
                                manifest,
                                &self.root_patches,
                                &self.workspace_members_map,
                                false,
                            ) {
                                let mut glob_sib: Option<PathBuf> = None;
                                let dep_opt = match resolved {
                                    ResolvedImportTarget::Dir(d) => self.load_dir_package(&d, LoadMode::Production, manifest, false).ok(),
                                    ResolvedImportTarget::File(f) => {
                                        if let Some(sib) = sibling_file_exports.get(&f) {
                                            glob_sib = Some(f.clone());
                                            Some(sib.clone())
                                        } else {
                                            self.load_single_file(&f, LoadMode::Production, manifest, false).ok()
                                        }
                                    }
                                    _ => None,
                                };
                                if let Some(dep_exp) = dep_opt {
                                    f_pkgs.extend(&dep_exp.included_pkgs);
                                    for (orig, actual) in &dep_exp.pub_symbols {
                                        if let Some(ref sf) = glob_sib {
                                            sibling_reexport_links.push((
                                                pf.path.clone(),
                                                orig.clone(),
                                                sf.clone(),
                                                orig.clone(),
                                            ));
                                        }
                                        let entry = f_syms.entry(orig.clone()).or_insert_with(|| (actual.clone(), BTreeSet::new()));
                                        entry.1.extend(dep_exp.pkgs_for_symbol(orig));
                                    }
                                    for (orig, canon) in &dep_exp.pub_attrs {
                                        f_attrs.insert(orig.clone(), canon.clone());
                                    }
                                }
                            }
                        }
                        ImportKind::Selective { segments, names } => {
                            if let Ok(resolved) = resolve_dotted_import(
                                &pf.path,
                                pkg_dir,
                                segments,
                                manifest,
                                &self.root_patches,
                                &self.workspace_members_map,
                                false,
                            ) {
                                let mut sel_sib: Option<PathBuf> = None;
                                let dep_opt = match resolved {
                                    ResolvedImportTarget::Dir(d) => self.load_dir_package(&d, LoadMode::Production, manifest, false).ok(),
                                    ResolvedImportTarget::File(f) => {
                                        if let Some(sib) = sibling_file_exports.get(&f) {
                                            sel_sib = Some(f.clone());
                                            Some(sib.clone())
                                        } else {
                                            self.load_single_file(&f, LoadMode::Production, manifest, false).ok()
                                        }
                                    }
                                    _ => None,
                                };
                                if let Some(dep_exp) = dep_opt {
                                    for named in names {
                                        if let Ok(target_sym) = resolve_imported_item(&dep_exp, &named.name, raw_path) {
                                            let pkgs = dep_exp.pkgs_for_symbol(&named.name);
                                            let local_name = named.alias.clone().unwrap_or_else(|| named.name.clone());
                                            if let Some(ref sf) = sel_sib {
                                                sibling_reexport_links.push((
                                                    pf.path.clone(),
                                                    local_name.clone(),
                                                    sf.clone(),
                                                    named.name.clone(),
                                                ));
                                            }
                                            f_pkgs.extend(&pkgs);
                                            let entry = f_syms.entry(local_name.clone()).or_insert_with(|| (target_sym, BTreeSet::new()));
                                            entry.1.extend(&pkgs);
                                            if let Some(canon) = dep_exp.pub_attrs.get(&named.name) {
                                                f_attrs.insert(local_name, canon.clone());
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        ImportKind::FilePath(_) => {}
                    }
                }
                for map in [&mut self.file_exports, &mut sibling_file_exports] {
                    if let Some(sexp) = map.get_mut(&pf.path) {
                        sexp.included_pkgs.extend(&f_pkgs);
                        for (sym, (actual, pkgs)) in &f_syms {
                            sexp.all_symbols.insert(sym.clone());
                            sexp.pub_symbols.entry(sym.clone()).or_insert_with(|| actual.clone());
                            sexp.pub_symbol_pkgs.entry(sym.clone()).or_default().extend(pkgs);
                        }
                        for (attr_name, canon) in &f_attrs {
                            sexp.all_attrs.insert(attr_name.clone());
                            sexp.pub_attrs.entry(attr_name.clone()).or_insert_with(|| canon.clone());
                        }
                    }
                }
            }
        }

        // Phase 2: resolve & load all imported dependency packages (ALWAYS in Production mode!)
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
                            "error[E0109]: string-path import `import \"{}\"` in `{}` is removed; use dotted module import `import {}` (access via `mod.sym`), `import {}.*`, or `import {}.{{Name}}`",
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
                                let dep_exp = self.load_dir_package(
                                    &d,
                                    LoadMode::Production,
                                    manifest,
                                    false,
                                )?.effective_for_caller(pkg_root_id);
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
                            ResolvedImportTarget::File(f) => {
                                let dep_exp = (if let Some(sib) = sibling_file_exports.get(&f) {
                                    sib.clone()
                                } else {
                                    self.load_single_file(
                                        &f,
                                        LoadMode::Production,
                                        manifest,
                                        false,
                                    )?
                                }).effective_for_caller(pkg_root_id);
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
                                let dep_exp = self.load_dir_package(
                                    &d,
                                    LoadMode::Production,
                                    manifest,
                                    false,
                                )?.effective_for_caller(pkg_root_id);
                                let target_sym = resolve_imported_item(&dep_exp, &item, raw_path)?;
                                let pkgs = dep_exp.pkgs_for_symbol(&item);
                                let local_name = alias.clone().unwrap_or_else(|| item.clone());
                                if do_reexport {
                                    reexport_pkgs.extend(&pkgs);
                                    let entry = reexport_symbols
                                        .entry(local_name.clone())
                                        .or_insert_with(|| (target_sym.clone(), BTreeSet::new()));
                                    entry.1.extend(&pkgs);
                                    if let Some(canon_attr) = dep_exp.pub_attrs.get(&item) {
                                        reexport_attrs.insert(local_name.clone(), canon_attr.clone());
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
                            ResolvedImportTarget::ItemInFile { file: f, item } => {
                                let dep_exp = (if let Some(sib) = sibling_file_exports.get(&f) {
                                    sib.clone()
                                } else {
                                    self.load_single_file(
                                        &f,
                                        LoadMode::Production,
                                        manifest,
                                        false,
                                    )?
                                }).effective_for_caller(pkg_root_id);
                                let target_sym = resolve_imported_item(&dep_exp, &item, raw_path)?;
                                let pkgs = dep_exp.pkgs_for_symbol(&item);
                                let local_name = alias.clone().unwrap_or_else(|| item.clone());
                                if do_reexport {
                                    reexport_pkgs.extend(&pkgs);
                                    let entry = reexport_symbols
                                        .entry(local_name.clone())
                                        .or_insert_with(|| (target_sym.clone(), BTreeSet::new()));
                                    entry.1.extend(&pkgs);
                                    if let Some(canon_attr) = dep_exp.pub_attrs.get(&item) {
                                        reexport_attrs.insert(local_name.clone(), canon_attr.clone());
                                    }
                                }
                                if let Some(canon_attr) = dep_exp.pub_attrs.get(&item) {
                                    bindings
                                        .direct_attrs
                                        .insert(local_name.clone(), canon_attr.clone());
                                }
                                if sibling_file_exports.contains_key(&f) {
                                    bindings.selective_file_imports.push((
                                        local_name.clone(),
                                        f.clone(),
                                        item.clone(),
                                    ));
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
                        let mut glob_sibling_file: Option<PathBuf> = None;
                        let dep_exp = (match resolved {
                            ResolvedImportTarget::Dir(d) => self.load_dir_package(
                                &d,
                                LoadMode::Production,
                                manifest,
                                false,
                            )?,
                            ResolvedImportTarget::File(f) => {
                                if let Some(sib) = sibling_file_exports.get(&f) {
                                    glob_sibling_file = Some(f.clone());
                                    sib.clone()
                                } else {
                                    self.load_single_file(
                                        &f,
                                        LoadMode::Production,
                                        manifest,
                                        false,
                                    )?
                                }
                            }
                            _ => {
                                return Err(format!(
                                    "wildcard import `{}.*` must target a package",
                                    segments.join(".")
                                ));
                            }
                        }).effective_for_caller(pkg_root_id);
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
                            if let Some((prev_actual, prev_stems)) =
                                glob_seen_syms.get_mut(orig)
                            {
                                if prev_actual != actual {
                                    if !prev_stems.contains(&dep_exp.stem) {
                                        prev_stems.push(dep_exp.stem.clone());
                                    }
                                    prev_stems.sort();
                                    bindings.direct_aliases.remove(orig);
                                    bindings
                                        .selective_file_imports
                                        .retain(|(ln, _, _)| ln != orig);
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
                            if let Some(ref sf) = glob_sibling_file {
                                bindings.selective_file_imports.push((
                                    orig.clone(),
                                    sf.clone(),
                                    orig.clone(),
                                ));
                            }
                            if orig != actual {
                                bindings.direct_aliases.insert(
                                    orig.clone(),
                                    (actual.clone(), dep_exp.pkgs_for_symbol(orig)),
                                );
                            }
                        }
                        for (sym, mods) in &dep_exp.ambiguous_symbols {
                            bindings
                                .ambiguous_locals
                                .entry(sym.clone())
                                .or_insert_with(|| mods.clone());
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
                        let mut selective_sibling_file: Option<PathBuf> = None;
                        let dep_exp = (match resolved {
                            ResolvedImportTarget::Dir(d) => self.load_dir_package(
                                &d,
                                LoadMode::Production,
                                manifest,
                                false,
                            )?,
                            ResolvedImportTarget::File(f) => {
                                if let Some(sib) = sibling_file_exports.get(&f) {
                                    selective_sibling_file = Some(f.clone());
                                    sib.clone()
                                } else {
                                    self.load_single_file(
                                        &f,
                                        LoadMode::Production,
                                        manifest,
                                        false,
                                    )?
                                }
                            }
                            _ => {
                                return Err(format!(
                                    "selective import `{}.{{...}}` must target a package",
                                    segments.join(".")
                                ));
                            }
                        }).effective_for_caller(pkg_root_id);
                        for named in names {
                            let target_sym =
                                resolve_imported_item(&dep_exp, &named.name, raw_path)?;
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
                            if let Some(ref sf) = selective_sibling_file {
                                bindings.selective_file_imports.push((
                                    local_name.clone(),
                                    sf.clone(),
                                    named.name.clone(),
                                ));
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

        // Phase 3: check for function/const/type-alias name collisions against already-loaded packages.
        // - Intra-package overloads (same `fn` name, distinct signatures in this package) NEVER collide.
        // - Complementary cross-package overloads (e.g. `abs(Int)` in `std/core/types` + `abs(Float)`
        //   in `std/math/math`) have disjoint erased signatures and merge cleanly under one name.
        // - Only a non-root dependency defining the SAME `(fn_name, erased_param_sig)` (or colliding
        //   with a `const`) gets alpha-renamed inside its package to `__p{pkg_id}__{name}`.
        let mut pkg_renames: BTreeMap<String, String> = BTreeMap::new();
        let mut exports = PackageExports {
            package_id: pkg_id,
            pkg_root_id,
            included_pkgs: BTreeSet::from([pkg_id]),
            stem: stem.to_string(),
            pub_symbols: BTreeMap::new(),
            pkg_symbols: BTreeMap::new(),
            ambiguous_symbols: BTreeMap::new(),
            source_file: if parsed_files.len() == 1 {
                Some(parsed_files[0].path.clone())
            } else {
                None
            },
            pub_symbol_pkgs: BTreeMap::new(),
            all_symbols: BTreeSet::new(),
            pub_attrs: BTreeMap::new(),
            pkg_attrs: BTreeMap::new(),
            all_attrs: BTreeSet::new(),
        };
        let mut dir_pub_targets: BTreeMap<String, (String, BTreeSet<String>)> = BTreeMap::new();
        let mut dir_pub_ambiguous: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let record_dir_export =
            |targets: &mut BTreeMap<String, (String, BTreeSet<String>)>,
             ambiguous: &mut BTreeMap<String, BTreeSet<String>>,
             sym: &str,
             actual: &str,
             src_stem: &str| {
                if let Some(mods) = ambiguous.get_mut(sym) {
                    mods.insert(src_stem.to_string());
                } else if let Some((first_actual, stems)) = targets.get_mut(sym) {
                    stems.insert(src_stem.to_string());
                    if first_actual != actual {
                        ambiguous.insert(sym.to_string(), stems.clone());
                    }
                } else {
                    targets.insert(
                        sym.to_string(),
                        (actual.to_string(), BTreeSet::from([src_stem.to_string()])),
                    );
                }
            };
        for prev in preloaded_exports {
            exports.included_pkgs.extend(prev.included_pkgs);
            for (k, mods) in prev.ambiguous_symbols {
                dir_pub_ambiguous.entry(k).or_default().extend(mods);
            }
            for (k, v) in prev.pub_symbols {
                record_dir_export(&mut dir_pub_targets, &mut dir_pub_ambiguous, &k, &v, &prev.stem);
                exports.pub_symbols.entry(k).or_insert(v);
            }
            for (k, v) in prev.pkg_symbols {
                record_dir_export(&mut dir_pub_targets, &mut dir_pub_ambiguous, &k, &v, &prev.stem);
                exports.pkg_symbols.entry(k).or_insert(v);
            }
            for (k, ps) in prev.pub_symbol_pkgs {
                exports.pub_symbol_pkgs.entry(k).or_default().extend(ps);
            }
            for s in prev.all_symbols {
                exports.all_symbols.insert(s);
            }
            for (k, v) in prev.pub_attrs {
                exports.pub_attrs.entry(k).or_insert(v);
            }
            for (k, v) in prev.pkg_attrs {
                exports.pkg_attrs.entry(k).or_insert(v);
            }
            for a in prev.all_attrs {
                exports.all_attrs.insert(a);
            }
        }
        let mut pkg_local_attrs: BTreeMap<String, String> = BTreeMap::new();

        // Snapshot type aliases visible to this package (with namespace-rewritten base types)
        // so `canonical_fn_sig` matches `taut-verify`'s post-rewrite `overload_sig_key` exactly!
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

        // Pre-detect cross-file `fn` / `const` collisions inside this multi-file package!
        // When sibling modules in the same package (e.g. `backend/exe_macho.taut`, `backend/exe_elf.taut`)
        // each define a function (private, `pub(pkg)`, OR `pub`) with the same `(name, erased_param_sig)`,
        // isolate each module's definition under `__p{pkg_id}_{stem}__{name}` so module-qualified calls
        // (`exe_macho.foo(...)` / `exe_elf.foo(...)`) resolve cleanly without E0202, while same-file
        // duplicates and unqualified/package-level ambiguous references still fail closed with E0202!
        let mut intra_fn_sig_files: BTreeMap<(String, String), BTreeSet<u32>> = BTreeMap::new();
        let mut intra_pub_fn_sig_files: BTreeMap<(String, String), BTreeSet<u32>> = BTreeMap::new();
        let mut intra_fn_name_files: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        let mut intra_const_files: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        if parsed_files.len() > 1 {
            for (pf, bindings) in parsed_files.iter().zip(file_bindings.iter()) {
                for item in &pf.items {
                    match item {
                        Item::Fn(f) if !f.is_test && f.name != "main" => {
                            let sig = canonical_fn_sig(f, bindings);
                            intra_fn_sig_files
                                .entry((f.name.clone(), sig.clone()))
                                .or_default()
                                .insert(pf.file_id);
                            if (f.is_pub || f.is_pub_pkg) && !pf.is_test {
                                intra_pub_fn_sig_files
                                    .entry((f.name.clone(), sig))
                                    .or_default()
                                    .insert(pf.file_id);
                            }
                            intra_fn_name_files
                                .entry(f.name.clone())
                                .or_default()
                                .insert(pf.file_id);
                        }
                        Item::Const(c) => {
                            intra_const_files
                                .entry(c.name.clone())
                                .or_default()
                                .insert(pf.file_id);
                        }
                        _ => {}
                    }
                }
            }
        }
        let mut file_renames: BTreeMap<u32, BTreeMap<String, String>> = BTreeMap::new();
        let mut pub_file_collisions: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut stem_to_prod_fid: BTreeMap<String, u32> = BTreeMap::new();
        if parsed_files.len() > 1 {
            let mut used_slugs: BTreeMap<String, usize> = BTreeMap::new();
            for (pf, bindings) in parsed_files.iter().zip(file_bindings.iter()) {
                let raw_stem = source_file_stem(&pf.path);
                let base_slug: String = raw_stem
                    .chars()
                    .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
                    .collect();
                let base_slug = if base_slug.is_empty() { "file".to_string() } else { base_slug };
                let slug_ord = used_slugs.entry(base_slug.clone()).or_insert(0);
                let slug = if *slug_ord == 0 {
                    base_slug.clone()
                } else {
                    format!("{}_{}", base_slug, *slug_ord)
                };
                *slug_ord += 1;
                if !pf.is_test {
                    stem_to_prod_fid.insert(raw_stem.clone(), pf.file_id);
                }
                for item in &pf.items {
                    match item {
                        Item::Fn(f)
                            if !f.is_test
                                && f.name != "main"
                                && !f.attrs.iter().any(|a| {
                                    a.name == "ffi.export" || a.name.ends_with(".export")
                                }) =>
                        {
                            let sig = canonical_fn_sig(f, bindings);
                            let is_exported = (f.is_pub || f.is_pub_pkg) && !pf.is_test;
                            let should_mangle = if is_exported {
                                intra_pub_fn_sig_files
                                    .get(&(f.name.clone(), sig))
                                    .is_some_and(|fids| fids.len() > 1)
                            } else {
                                let multi_fn = intra_fn_sig_files
                                    .get(&(f.name.clone(), sig))
                                    .is_some_and(|fids| fids.len() > 1);
                                let other_const = intra_const_files
                                    .get(&f.name)
                                    .is_some_and(|fids| fids.iter().any(|&fid| fid != pf.file_id));
                                multi_fn || other_const
                            };
                            if should_mangle {
                                let mangled = format!("__p{}_{}__{}", pkg_id, slug, f.name);
                                file_renames
                                    .entry(pf.file_id)
                                    .or_default()
                                    .insert(f.name.clone(), mangled);
                                if is_exported {
                                    pub_file_collisions
                                        .entry(f.name.clone())
                                        .or_default()
                                        .insert(raw_stem.clone());
                                }
                            }
                        }
                        Item::Const(c) if !c.is_pub && !c.is_pub_pkg => {
                            let multi_const = intra_const_files
                                .get(&c.name)
                                .is_some_and(|fids| fids.len() > 1);
                            let other_fn = intra_fn_name_files
                                .get(&c.name)
                                .is_some_and(|fids| fids.iter().any(|&fid| fid != pf.file_id));
                            if multi_const || other_fn {
                                let mangled = format!("__p{}_{}__{}", pkg_id, slug, c.name);
                                file_renames
                                    .entry(pf.file_id)
                                    .or_default()
                                    .insert(c.name.clone(), mangled);
                            }
                        }
                        _ => {}
                    }
                }
            }
            pub_file_collisions.retain(|_, stems| stems.len() > 1);
            // Allow `<stem>_test.taut` to resolve its paired `<stem>.taut`'s file-scoped helpers
            // unless the test file defines its own local symbol of that name.
            for pf in &parsed_files {
                if !pf.is_test {
                    continue;
                }
                let raw_stem = source_file_stem(&pf.path);
                if let Some(prod_stem) = raw_stem.strip_suffix("_test")
                    && let Some(&prod_fid) = stem_to_prod_fid.get(prod_stem)
                    && let Some(prod_map) = file_renames.get(&prod_fid).cloned()
                {
                    let mut test_defined = BTreeSet::new();
                    for item in &pf.items {
                        match item {
                            Item::Fn(f) => {
                                test_defined.insert(f.name.clone());
                            }
                            Item::Const(c) => {
                                test_defined.insert(c.name.clone());
                            }
                            _ => {}
                        }
                    }
                    let entry = file_renames.entry(pf.file_id).or_default();
                    for (orig, mangled) in prod_map {
                        if !test_defined.contains(&orig) {
                            entry.entry(orig).or_insert(mangled);
                        }
                    }
                }
            }
        }

        // Pre-detect which function names in this package collide with an ALREADY-loaded package's
        // identical `(name, canonical_sig_key)` or const name (never colliding with sibling overloads).
        let mut colliding_fn_names: BTreeSet<String> = BTreeSet::new();
        for (pf, bindings) in parsed_files.iter().zip(file_bindings.iter()) {
            for item in &pf.items {
                if let Item::Fn(f) = item {
                    if file_renames
                        .get(&pf.file_id)
                        .is_some_and(|m| m.contains_key(&f.name))
                    {
                        continue;
                    }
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
                        let collides_fn = self
                            .global_fn_sigs
                            .get(&f.name)
                            .is_some_and(|sigs| sigs.contains(&sig));
                        if collides_const || collides_fn {
                            colliding_fn_names.insert(f.name.clone());
                        }
                    }
                }
            }
        }

        let mut newly_claimed_fns: Vec<(String, String)> = Vec::new();
        let mut newly_claimed_consts: Vec<String> = Vec::new();
        let mut newly_claimed_type_aliases: Vec<(String, TypeAliasDecl)> = Vec::new();

        for (pf, bindings) in parsed_files.iter().zip(file_bindings.iter()) {
            let pf_stem = source_file_stem(&pf.path);
            for item in &pf.items {
                match item {
                    Item::Fn(f) => {
                        exports.all_symbols.insert(f.name.clone());
                        let actual = if let Some(mangled) = file_renames
                            .get(&pf.file_id)
                            .and_then(|m| m.get(&f.name))
                        {
                            mangled.clone()
                        } else if colliding_fn_names.contains(&f.name) {
                            let mangled = format!("__p{}__{}", pkg_id, f.name);
                            pkg_renames.insert(f.name.clone(), mangled.clone());
                            mangled
                        } else {
                            f.name.clone()
                        };
                        let sig = canonical_fn_sig(f, bindings);
                        newly_claimed_fns.push((actual.clone(), sig));
                        if (f.is_pub || f.is_pub_pkg) && !pf.is_test {
                            record_dir_export(
                                &mut dir_pub_targets,
                                &mut dir_pub_ambiguous,
                                &f.name,
                                &actual,
                                &pf_stem,
                            );
                        }
                        if !pub_file_collisions.contains_key(&f.name)
                            && !dir_pub_ambiguous.contains_key(&f.name)
                        {
                            if f.is_pub && !pf.is_test {
                                if actual != f.name {
                                    pkg_renames
                                        .entry(f.name.clone())
                                        .or_insert_with(|| actual.clone());
                                }
                                exports.pub_symbols.insert(f.name.clone(), actual);
                                exports.pub_symbol_pkgs.entry(f.name.clone()).or_default().insert(pkg_id);
                            } else if f.is_pub_pkg && !pf.is_test {
                                if actual != f.name {
                                    pkg_renames
                                        .entry(f.name.clone())
                                        .or_insert_with(|| actual.clone());
                                }
                                exports.pkg_symbols.insert(f.name.clone(), actual);
                                exports.pub_symbol_pkgs.entry(f.name.clone()).or_default().insert(pkg_id);
                            }
                        }
                        for attr in &f.attrs {
                            if attr.name == "gpu.specialize" || attr.name.ends_with(".specialize") {
                                for arg in &attr.args {
                                    if let Some(spec_name) = &arg.key {
                                        exports.all_symbols.insert(spec_name.clone());
                                        if f.is_pub && !pf.is_test {
                                            exports.pub_symbols.insert(spec_name.clone(), spec_name.clone());
                                            exports.pub_symbol_pkgs.entry(spec_name.clone()).or_default().insert(pkg_id);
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
                        let actual = if !c.is_pub
                            && !c.is_pub_pkg
                            && let Some(mangled) = file_renames
                                .get(&pf.file_id)
                                .and_then(|m| m.get(&c.name))
                        {
                            mangled.clone()
                        } else if !is_root && collides {
                            let mangled = format!("__p{}__{}", pkg_id, c.name);
                            pkg_renames.insert(c.name.clone(), mangled.clone());
                            mangled
                        } else {
                            c.name.clone()
                        };
                        newly_claimed_consts.push(actual.clone());
                        if c.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(c.name.clone(), actual);
                            exports.pub_symbol_pkgs.entry(c.name.clone()).or_default().insert(pkg_id);
                        } else if c.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(c.name.clone(), actual);
                            exports.pub_symbol_pkgs.entry(c.name.clone()).or_default().insert(pkg_id);
                        }
                    }
                    Item::ExternFn(ef) => {
                        exports.all_symbols.insert(ef.name.clone());
                        if ef.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(ef.name.clone(), ef.name.clone());
                            exports.pub_symbol_pkgs.entry(ef.name.clone()).or_default().insert(pkg_id);
                        } else if ef.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(ef.name.clone(), ef.name.clone());
                            exports.pub_symbol_pkgs.entry(ef.name.clone()).or_default().insert(pkg_id);
                        }
                    }
                    Item::Record(r) => {
                        exports.all_symbols.insert(r.name.clone());
                        if r.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(r.name.clone(), r.name.clone());
                            exports.pub_symbol_pkgs.entry(r.name.clone()).or_default().insert(pkg_id);
                        } else if r.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(r.name.clone(), r.name.clone());
                            exports.pub_symbol_pkgs.entry(r.name.clone()).or_default().insert(pkg_id);
                        }
                    }
                    Item::Enum(e) => {
                        exports.all_symbols.insert(e.name.clone());
                        if e.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(e.name.clone(), e.name.clone());
                            exports.pub_symbol_pkgs.entry(e.name.clone()).or_default().insert(pkg_id);
                            for v in &e.variants {
                                let qual = format!("{}.{}", e.name, v.name);
                                exports.all_symbols.insert(v.name.clone());
                                exports.pub_symbols.entry(v.name.clone()).or_insert(qual);
                                exports.pub_symbol_pkgs.entry(v.name.clone()).or_default().insert(pkg_id);
                            }
                        } else if e.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(e.name.clone(), e.name.clone());
                            exports.pub_symbol_pkgs.entry(e.name.clone()).or_default().insert(pkg_id);
                            for v in &e.variants {
                                let qual = format!("{}.{}", e.name, v.name);
                                exports.all_symbols.insert(v.name.clone());
                                exports.pkg_symbols.entry(v.name.clone()).or_insert(qual);
                                exports.pub_symbol_pkgs.entry(v.name.clone()).or_default().insert(pkg_id);
                            }
                        }
                    }
                    Item::Bitfield(b) => {
                        exports.all_symbols.insert(b.name.clone());
                        if b.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(b.name.clone(), b.name.clone());
                            exports.pub_symbol_pkgs.entry(b.name.clone()).or_default().insert(pkg_id);
                        } else if b.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(b.name.clone(), b.name.clone());
                            exports.pub_symbol_pkgs.entry(b.name.clone()).or_default().insert(pkg_id);
                        }
                    }
                    Item::Union(u) => {
                        exports.all_symbols.insert(u.name.clone());
                        if u.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(u.name.clone(), u.name.clone());
                            exports.pub_symbol_pkgs.entry(u.name.clone()).or_default().insert(pkg_id);
                        } else if u.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(u.name.clone(), u.name.clone());
                            exports.pub_symbol_pkgs.entry(u.name.clone()).or_default().insert(pkg_id);
                        }
                    }
                    Item::TypeAlias(t) => {
                        exports.all_symbols.insert(t.name.clone());
                        let actual = if self.global_type_alias_names.contains(&t.name) {
                            let mangled = format!("__p{}__{}", pkg_id, t.name);
                            pkg_renames.insert(t.name.clone(), mangled.clone());
                            mangled
                        } else {
                            t.name.clone()
                        };
                        let mut ta_reg = t.clone();
                        ta_reg.name = actual.clone();
                        newly_claimed_type_aliases.push((actual.clone(), ta_reg));
                        if t.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(t.name.clone(), actual);
                            exports.pub_symbol_pkgs.entry(t.name.clone()).or_default().insert(pkg_id);
                        } else if t.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(t.name.clone(), actual);
                            exports.pub_symbol_pkgs.entry(t.name.clone()).or_default().insert(pkg_id);
                        }
                    }
                    Item::Interface(i) => {
                        exports.all_symbols.insert(i.name.clone());
                        if i.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(i.name.clone(), i.name.clone());
                            exports.pub_symbol_pkgs.entry(i.name.clone()).or_default().insert(pkg_id);
                        } else if i.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(i.name.clone(), i.name.clone());
                            exports.pub_symbol_pkgs.entry(i.name.clone()).or_default().insert(pkg_id);
                        }
                    }
                    Item::Macro(m) => {
                        exports.all_symbols.insert(m.name.clone());
                        if m.is_pub && !pf.is_test {
                            exports.pub_symbols.insert(m.name.clone(), m.name.clone());
                            exports.pub_symbol_pkgs.entry(m.name.clone()).or_default().insert(pkg_id);
                        } else if m.is_pub_pkg && !pf.is_test {
                            exports.pkg_symbols.insert(m.name.clone(), m.name.clone());
                            exports.pub_symbol_pkgs.entry(m.name.clone()).or_default().insert(pkg_id);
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
        for (tname, ta) in newly_claimed_type_aliases {
            self.global_type_alias_names.insert(tname.clone());
            self.global_type_aliases.insert(tname, ta);
        }

        for (fname, stems) in &pub_file_collisions {
            dir_pub_ambiguous
                .entry(fname.clone())
                .or_default()
                .extend(stems.iter().cloned());
        }
        for (fname, stems) in &dir_pub_ambiguous {
            exports.pub_symbols.remove(fname);
            exports.pkg_symbols.remove(fname);
            exports
                .ambiguous_symbols
                .insert(fname.clone(), stems.iter().cloned().collect());
        }

        // Sync BOTH `file_renames` and `pkg_renames` into `self.file_exports`, then propagate
        // through intra-package `pub import` facade chains and refresh sibling `file_bindings`!
        if files.len() > 1 {
            for pf in &parsed_files {
                if let Some(fexp) = self.file_exports.get_mut(&pf.path) {
                    if let Some(fmap) = file_renames.get(&pf.file_id) {
                        for (orig, mangled) in fmap {
                            if let Some(actual) = fexp.pub_symbols.get_mut(orig) {
                                *actual = mangled.clone();
                            }
                            if let Some(actual) = fexp.pkg_symbols.get_mut(orig) {
                                *actual = mangled.clone();
                            }
                        }
                    }
                    for (orig, mangled) in &pkg_renames {
                        let file_mangled = file_renames
                            .get(&pf.file_id)
                            .is_some_and(|m| m.contains_key(orig));
                        if !file_mangled {
                            if let Some(actual) = fexp.pub_symbols.get_mut(orig)
                                && actual == orig
                            {
                                *actual = mangled.clone();
                            }
                            if let Some(actual) = fexp.pkg_symbols.get_mut(orig)
                                && actual == orig
                            {
                                *actual = mangled.clone();
                            }
                        }
                    }
                }
            }
            for _ in 0..=sibling_reexport_links.len() {
                let mut changed = false;
                for (facade_path, local_name, src_path, orig_item) in &sibling_reexport_links {
                    let src_actual = self
                        .file_exports
                        .get(src_path)
                        .and_then(|e| e.pub_symbols.get(orig_item))
                        .cloned();
                    if let Some(new_actual) = src_actual
                        && let Some(fexp) = self.file_exports.get_mut(facade_path)
                        && let Some(cur) = fexp.pub_symbols.get_mut(local_name)
                        && *cur != new_actual
                    {
                        *cur = new_actual;
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
            for (facade_path, local_name, _, _) in &sibling_reexport_links {
                if let Some(new_actual) = self
                    .file_exports
                    .get(facade_path)
                    .and_then(|e| e.pub_symbols.get(local_name))
                    .cloned()
                    && let Some((cur, _)) = reexport_symbols.get_mut(local_name)
                {
                    *cur = new_actual;
                }
            }
            for bindings in &mut file_bindings {
                for ns_exp in bindings.namespaces.values_mut() {
                    if let Some(ref sf) = ns_exp.source_file
                        && let Some(updated) = self.file_exports.get(sf)
                    {
                        for (orig, actual) in &mut ns_exp.pub_symbols {
                            if let Some(new_actual) = updated.pub_symbols.get(orig) {
                                *actual = new_actual.clone();
                            }
                        }
                        for (orig, actual) in &mut ns_exp.pkg_symbols {
                            if let Some(new_actual) = updated.pkg_symbols.get(orig) {
                                *actual = new_actual.clone();
                            }
                        }
                    }
                }
                let sel_imports = bindings.selective_file_imports.clone();
                for (local_name, sf, orig_item) in sel_imports {
                    if let Some(updated) = self.file_exports.get(&sf)
                        && let Some(mangled) = updated
                            .pub_symbols
                            .get(&orig_item)
                            .or_else(|| updated.pkg_symbols.get(&orig_item))
                        && mangled != &local_name
                    {
                        bindings
                            .direct_aliases
                            .insert(local_name, (mangled.clone(), vec![pkg_id]));
                    }
                }
            }
        }

        // Merge `pub import` re-exports into this package's public exports (local items win on conflict,
        // and never mask a directory-level ambiguous collision).
        exports.included_pkgs.extend(reexport_pkgs);
        for (sym, (actual, pkgs)) in reexport_symbols {
            exports.all_symbols.insert(sym.clone());
            if !exports.ambiguous_symbols.contains_key(&sym) {
                exports.pub_symbols.entry(sym.clone()).or_insert(actual);
                exports
                    .pub_symbol_pkgs
                    .entry(sym)
                    .or_default()
                    .extend(pkgs);
            }
        }
        for (attr_name, canon) in reexport_attrs {
            exports.all_attrs.insert(attr_name.clone());
            exports.pub_attrs.entry(attr_name).or_insert(canon);
        }

        // Phase 4: rewrite namespace qualifiers & local/collision aliases inside each file's items,
        // recording every qualified access span into `self.file_visibility[pf.file_id]`.
        for (mut pf, mut bindings) in parsed_files.into_iter().zip(file_bindings.into_iter()) {
            let local_defined_syms: BTreeSet<String> = pf
                .items
                .iter()
                .filter_map(|it| match it {
                    Item::Fn(f) => Some(f.name.clone()),
                    Item::Const(c) => Some(c.name.clone()),
                    Item::TypeAlias(t) => Some(t.name.clone()),
                    _ => None,
                })
                .collect();
            for (orig, mangled) in &pkg_renames {
                for ns_exp in bindings.namespaces.values_mut() {
                    if ns_exp.included_pkgs.contains(&pkg_id) {
                        if let Some(actual) = ns_exp.pub_symbols.get_mut(orig) {
                            if actual == orig {
                                *actual = mangled.clone();
                            }
                        }
                        if let Some(actual) = ns_exp.pkg_symbols.get_mut(orig) {
                            if actual == orig {
                                *actual = mangled.clone();
                            }
                        }
                    }
                }
                for (mapped, pkgs) in bindings.direct_aliases.values_mut() {
                    if pkgs.contains(&pkg_id) && mapped == orig {
                        *mapped = mangled.clone();
                    }
                }
                if !dir_pub_ambiguous.contains_key(orig) || local_defined_syms.contains(orig) {
                    bindings
                        .direct_aliases
                        .entry(orig.clone())
                        .or_insert_with(|| (mangled.clone(), Vec::new()));
                }
            }
            let pf_file_renames = file_renames.get(&pf.file_id);
            if let Some(fmap) = pf_file_renames {
                for (orig, mangled) in fmap {
                    // File-scoped functions/consts shadow any package-level alias for `orig` inside their own file.
                    bindings
                        .direct_aliases
                        .insert(orig.clone(), (mangled.clone(), Vec::new()));
                }
            }
            let explicit_direct = &self.file_visibility[pf.file_id as usize].direct_items;
            for (fname, stems) in &dir_pub_ambiguous {
                let defined_here = local_defined_syms.contains(fname)
                    || pf_file_renames.is_some_and(|m| m.contains_key(fname));
                if !defined_here
                    && !bindings.direct_aliases.contains_key(fname)
                    && !explicit_direct.contains_key(fname)
                {
                    bindings
                        .ambiguous_locals
                        .insert(fname.clone(), stems.iter().cloned().collect());
                }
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
                    if let Some(mangled) = pf_file_renames.and_then(|m| m.get(&f.name)) {
                        f.name = mangled.clone();
                    } else if let Some(mangled) = pkg_renames.get(&f.name) {
                        f.name = mangled.clone();
                    }
                } else if let Item::Const(c) = item {
                    if !c.is_pub
                        && !c.is_pub_pkg
                        && let Some(mangled) = pf_file_renames.and_then(|m| m.get(&c.name))
                    {
                        c.name = mangled.clone();
                    } else if let Some(mangled) = pkg_renames.get(&c.name) {
                        c.name = mangled.clone();
                    }
                } else if let Item::TypeAlias(t) = item {
                    if let Some(mangled) = pkg_renames.get(&t.name) {
                        t.name = mangled.clone();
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
) -> Result<String, String> {
    if let Some(mods) = dep_exp.ambiguous_symbols.get(item_name) {
        return Err(format!(
            "error[E0202]: ambiguous item `{}` exported with colliding signature by multiple modules in `{}` ({}); import and qualify the specific module (e.g. `{}.{}`)",
            item_name,
            import_path,
            mods.join(", "),
            mods.first().map(|s| s.as_str()).unwrap_or("mod"),
            item_name
        ));
    }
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
    // 3. Installed release / package-manager layout relative to `taut` binary:
    //    <exe_dir>/std, <prefix>/std, <prefix>/share/taut/std (Homebrew, .deb, .rpm), <prefix>/lib/taut/std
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

pub(super) fn resolve_under_base(
    base: &Path,
    tail: &[String],
    allow_item_leaf: bool,
) -> Option<ResolvedImportTarget> {
    let mut p = base.to_path_buf();
    for seg in tail {
        p.push(seg);
    }
    // 1. Exact `.taut` or literate `.taut.md` file match (e.g. `std/collections/map.taut` or `demo/math.taut.md`)
    let as_file = p.with_extension("taut");
    if as_file.is_file() {
        return Some(ResolvedImportTarget::File(
            fs::canonicalize(&as_file).unwrap_or(as_file),
        ));
    }
    let as_lit_md = PathBuf::from(format!("{}.taut.md", p.display()));
    if as_lit_md.is_file() {
        return Some(ResolvedImportTarget::File(
            fs::canonicalize(&as_lit_md).unwrap_or(as_lit_md),
        ));
    }
    // 2. Directory package match (containing at least one `.taut` or `.taut.md` file!)
    if p.is_dir() && dir_has_tn_files(&p) {
        return Some(ResolvedImportTarget::Dir(
            fs::canonicalize(&p).unwrap_or(p),
        ));
    }
    // 3. Item-leaf match (e.g. `import std.text.contains` or `import codec.parser.answer`)
    if allow_item_leaf && tail.len() >= 2 {
        let item = tail.last()?.clone();
        let parent_tail = &tail[..tail.len() - 1];
        let mut parent_p = base.to_path_buf();
        for seg in parent_tail {
            parent_p.push(seg);
        }
        let parent_file = parent_p.with_extension("taut");
        if parent_file.is_file() {
            return Some(ResolvedImportTarget::ItemInFile {
                file: fs::canonicalize(&parent_file).unwrap_or(parent_file),
                item,
            });
        }
        let parent_lit_md = PathBuf::from(format!("{}.taut.md", parent_p.display()));
        if parent_lit_md.is_file() {
            return Some(ResolvedImportTarget::ItemInFile {
                file: fs::canonicalize(&parent_lit_md).unwrap_or(parent_lit_md),
                item,
            });
        }
        if parent_p.is_dir() && dir_has_tn_files(&parent_p) {
            return Some(ResolvedImportTarget::ItemInDir {
                dir: fs::canonicalize(&parent_p).unwrap_or(parent_p),
                item,
            });
        }
    }
    None
}

pub(super) fn dir_has_tn_files(dir: &Path) -> bool {
    let Ok(rd) = fs::read_dir(dir) else {
        return false;
    };
    for e in rd.flatten() {
        let p = e.path();
        if is_package_source_file(&p) {
            return true;
        }
    }
    false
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

    // 1. Standard library: `std.<rest>`
    if root_seg == "std" {
        if let Some(std_root) = find_std_root(current_file) {
            if let Some(res) = resolve_under_base(&std_root, tail, allow_item_leaf) {
                return Ok(res);
            }
        }
    }

    // 1b. Root/workspace `[patch.<dep>]` override takes top priority across entire transitive graph!
    if let Some((patch_root, patch_spec)) = root_patches.get(root_seg) {
        if let Some(dep_base) = resolve_dep_dir(patch_root, root_seg, patch_spec) {
            let dep_canon = fs::canonicalize(&dep_base).unwrap_or(dep_base);
            if let Some(res) = resolve_under_base(&dep_canon, tail, allow_item_leaf) {
                return Ok(res);
            }
        }
    }

    // 2. Current module root from `taut.toml`: `<module_name>.<rest>`
    if let Some(m) = manifest {
        if !m.name.is_empty() && root_seg == &m.name {
            if let Some(res) = resolve_under_base(&m.root_dir, tail, allow_item_leaf) {
                return Ok(res);
            }
        }
        // 3. Declared dependency in `taut.toml`: `<dep_name>.<rest>` (supports path, git, and registry deps!)
        if let Some(dep) = m.dependencies.get(root_seg) {
            if let Some(dep_base) = resolve_dep_dir(&m.root_dir, root_seg, dep) {
                let dep_canon = fs::canonicalize(&dep_base).unwrap_or(dep_base);
                if let Some(res) = resolve_under_base(&dep_canon, tail, allow_item_leaf) {
                    return Ok(res);
                }
            }
        }
    }

    // 3b. Workspace sibling package (declared in `[workspace] members = [...]`)
    if let Some(mem_dir) = workspace_members.get(root_seg) {
        let dep_canon = fs::canonicalize(mem_dir).unwrap_or_else(|_| mem_dir.clone());
        if let Some(res) = resolve_under_base(&dep_canon, tail, allow_item_leaf) {
            return Ok(res);
        }
    }

    // 4. Relative to current package directory (or parent workspace directory)
    if let Some(res) = resolve_under_base(pkg_dir, segments, allow_item_leaf) {
        return Ok(res);
    }
    if let Some(parent) = pkg_dir.parent() {
        if let Some(res) = resolve_under_base(parent, segments, allow_item_leaf) {
            return Ok(res);
        }
    }

    Err(format!(
        "cannot resolve package import `{}` from `{}`",
        segments.join("."),
        current_file.display()
    ))
}

