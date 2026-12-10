use super::*;


    #[test]
    fn importable_domain_attrs_e0216_collision_free_and_user_comptime_check() {
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();

        // 1. `import std.nn.gpu as g` -> `@g.kernel` resolves cleanly to canonical `"gpu.kernel"`!
        let gpu_path = repo_root.join("examples/showcase/__importable_gpu_attr_test.taut");
        let mut ov = BTreeMap::new();
        ov.insert(
            gpu_path.clone(),
            r#"
import std.nn.gpu as g

@g.kernel(grid_x = 8, grid_y = 1, grid_z = 1, group_x = 4, group_y = 1, group_z = 1)
pub fn clear_buf(inout out List[Float32]) {
    let i = gpu_global_id_x() as Int
    out[i] = 0.0 as Float32
}

pub fn main() Int { 0 }
"#
            .to_string(),
        );
        let gpu_prog = taut_pkg::load_package_with_overlays(
            &gpu_path,
            taut_pkg::LoadMode::Production,
            &BTreeMap::new(),
            &ov,
        )
        .expect("import std.nn.gpu as g should load");
        let clear_fn = gpu_prog
            .items
            .iter()
            .find_map(|it| match it {
                taut_syntax::Item::Fn(f) if f.name == "clear_buf" => Some(f),
                _ => None,
            })
            .expect("clear_buf fn");
        assert_eq!(clear_fn.attrs[0].name, "gpu.kernel");
        assert_eq!(clear_fn.attrs[0].display_name(), "g.kernel");
        let gpu_rep = check_program(&gpu_prog);
        assert!(
            gpu_rep.ok,
            "`import std.nn.gpu as g` + `@g.kernel` must verify cleanly, got: {:?}",
            gpu_rep.diagnostics
        );

        // 2. Strict `E0216` rejects EVERY unimported domain attribute (ZERO legacy fallback!) + typos!
        for (label, bad_src) in [
            ("unimported @gpu.kernel", "@gpu.kernel\npub fn k() { }\n"),
            ("unimported @mem.no_heap", "@mem.no_heap\npub fn f() Int { 0 }\n"),
            ("unimported @ffi.repr(C)", "@ffi.repr(C)\npub record R { x Int }\n"),
            ("unimported @verify.checkfree", "@verify.checkfree\npub fn f() Int { 0 }\n"),
            ("unimported @evolve.schema", "@evolve.schema(\"E\")\npub record E { x Int }\n"),
            ("unimported @lock.lattice", "@lock.lattice\npub enum L { A, B }\n"),
            ("unimported @sync.view", "@sync.view(\"v\")\npub record V { id Text }\n"),
            ("unimported @web.get", "@web.get(\"/x\")\npub fn h() Int { 0 }\n"),
            ("unimported @db.table", "@db.table(\"t\")\npub record T { id Int }\n"),
            ("typo @gpu.kernl", "import std.nn.gpu\n@gpu.kernl\npub fn k() { }\n"),
        ] {
            let p = parse(bad_src).expect(label);
            let r = check_program(&p);
            assert!(
                !r.ok && r.diagnostics.iter().any(|d| d.code == "E0216"),
                "expected E0216 for {}, got: {:?}",
                label,
                r.diagnostics
            );
        }

        // 2b. Per-file import hygiene: File A imports `std.ffi`, File B omits it -> File B MUST STILL fail `E0216`!
        let iso_tmp = std::env::temp_dir().join(format!(
            "taut_attr_isolation_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&iso_tmp);
        std::fs::create_dir_all(&iso_tmp).unwrap();
        std::fs::write(
            iso_tmp.join("taut.toml"),
            "[package]\nname = \"iso_test\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        std::fs::write(
            iso_tmp.join("a.taut"),
            "import std.ffi\n\n@ffi.repr(C)\npub record GoodC { x Int }\n",
        )
        .unwrap();
        std::fs::write(
            iso_tmp.join("b.taut"),
            "@ffi.repr(C)\npub record LeakedC { y Int }\n",
        )
        .unwrap();
        let iso_prog =
            taut_pkg::load_package(&iso_tmp, taut_pkg::LoadMode::Production)
                .expect("isolation package must load");
        let iso_rep = check_program(&iso_prog);
        let _ = std::fs::remove_dir_all(&iso_tmp);
        assert!(
            !iso_rep.ok && iso_rep.diagnostics.iter().any(|d| d.code == "E0216"),
            "file B without `import std.ffi` must still fail E0216 even when file A imports `std.ffi`, got: {:?}",
            iso_rep.diagnostics
        );

        // 3. Two independent user packages BOTH declaring `pub attr route(path Text)`:
        //    imported via `as http` and `as rpc` with ZERO collision + clean `attr_id(...)` reflection!
        let tmp = std::env::temp_dir().join(format!(
            "taut_domain_collision_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(tmp.join("acme/http")).unwrap();
        std::fs::create_dir_all(tmp.join("beta/rpc")).unwrap();
        std::fs::write(
            tmp.join("taut.toml"),
            "[package]\nname = \"demo_domains\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        std::fs::write(
            tmp.join("acme/http/http.taut"),
            r#"
pub attr route(path Text)

pub comptime fn http_routes_count() Int {
    len(fns_with_attr(attr_id(route)))
}
"#,
        )
        .unwrap();
        std::fs::write(
            tmp.join("beta/rpc/rpc.taut"),
            r#"
pub attr route(path Text)

pub comptime fn rpc_routes_count() Int {
    len(fns_with_attr(attr_id(route)))
}
"#,
        )
        .unwrap();
        std::fs::write(
            tmp.join("main.taut"),
            r#"
import demo_domains.acme.http as http
import demo_domains.beta.rpc as rpc

@http.route("/users")
pub fn get_users() Int { 1 }

@http.route("/orders")
pub fn get_orders() Int { 2 }

@rpc.route("users.list")
pub fn rpc_users() Int { 3 }

pub fn main() Int {
    let hc = comptime { http.http_routes_count() }
    let rc = comptime { rpc.rpc_routes_count() }
    assert hc == 2
    assert rc == 1
    hc * 10 + rc
}
"#,
        )
        .unwrap();
        let col_prog = taut_pkg::load_package(
            &tmp.join("main.taut"),
            taut_pkg::LoadMode::Production,
        )
        .expect("collision-free dual-domain package must load");
        let col_rep = check_program(&col_prog);
        let _ = std::fs::remove_dir_all(&tmp);
        assert!(
            col_rep.ok,
            "dual packages exporting `pub attr route` must verify with zero collision, got: {:?}",
            col_rep.diagnostics
        );

        // 4. User-defined architecture domain (`@layer.domain` / `@layer.infra` + `@comptime.check` + `callees_of`)
        //    proves ANY user can author a custom static verifier domain in pure Taut!
        let user_domain_bad = r#"
pub attr domain()
pub attr infra()

@comptime.check
pub comptime fn check_clean_architecture() {
    let domain_fns = fns_with_attr(attr_id(domain))
    let infra_fns = fns_with_attr(attr_id(infra))
    for df in domain_fns {
        for callee in callees_of(df) {
            for inf in infra_fns {
                if callee == inf.name {
                    compile_error_at(
                        df.span,
                        "ARCH001",
                        "clean-architecture violation: @domain fn `" ++ df.name ++ "` may not call @infra fn `" ++ inf.name ++ "`"
                    )
                }
            }
        }
    }
}

@infra
pub fn raw_sql_exec(x Int) Int { x }

@domain
pub fn calculate_discount(x Int) Int {
    raw_sql_exec(x)
}
"#;
        let ud_prog = parse(user_domain_bad).expect("parse user-defined @comptime.check domain");
        let ud_rep = check_program(&ud_prog);
        assert!(
            !ud_rep.ok
                && ud_rep
                    .diagnostics
                    .iter()
                    .any(|d| d.code == "ARCH001" && d.message.contains("calculate_discount") && d.message.contains("raw_sql_exec")),
            "user-defined @comptime.check domain must emit ARCH001, got: {:?}",
            ud_rep.diagnostics
        );
    }


    #[test]
    fn pub_import_reexports_symbols_and_attrs_without_leaking_private_imports() {
        let tmp = std::env::temp_dir().join(format!(
            "taut_pub_import_reexport_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(tmp.join("internal/core")).unwrap();
        std::fs::create_dir_all(tmp.join("internal/secret")).unwrap();
        std::fs::create_dir_all(tmp.join("facade/api")).unwrap();
        std::fs::write(
            tmp.join("taut.toml"),
            "[package]\nname = \"reexp\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        std::fs::write(
            tmp.join("internal/core/core.taut"),
            r#"
pub attr tagged(label Text)

pub record ItemVal {
    x Int
}

pub pure fn make_item(v Int) ItemVal {
    ItemVal { x = v }
}
"#,
        )
        .unwrap();
        std::fs::write(
            tmp.join("internal/secret/secret.taut"),
            r#"
pub attr hidden_tag(label Text)

pub pure fn secret_num() Int { 99 }
"#,
        )
        .unwrap();
        // `facade/api/api.taut` publicly re-exports `internal.core` (`pub import`),
        // while keeping `internal.secret` a PRIVATE `import` (must NOT re-export!).
        std::fs::write(
            tmp.join("facade/api/api.taut"),
            r#"
pub import reexp.internal.core.{tagged, ItemVal, make_item}
import reexp.internal.secret

pub pure fn facade_helper() Int {
    secret.secret_num()
}
"#,
        )
        .unwrap();
        std::fs::write(
            tmp.join("main_ok.taut"),
            r#"
import reexp.facade.api as api

@api.tagged("v1")
pub pure fn build(n Int) api.ItemVal {
    api.make_item(n + api.facade_helper())
}

pub fn main() Int {
    build(1).x
}
"#,
        )
        .unwrap();
        let ok_prog = taut_pkg::load_package(
            &tmp.join("main_ok.taut"),
            taut_pkg::LoadMode::Production,
        )
        .expect("pub import facade consumer must load");
        let ok_rep = check_program(&ok_prog);
        assert!(
            ok_rep.ok,
            "`pub import` re-exported fn, record, and pub attr must verify cleanly, got: {:?}",
            ok_rep.diagnostics
        );

        // Negative control: private `import reexp.internal.secret` inside `facade/api.taut`
        // must NOT leak `@api.hidden_tag` to consumers!
        std::fs::write(
            tmp.join("main_bad_attr.taut"),
            r#"
import reexp.facade.api as api

@api.hidden_tag("leak")
pub fn bad() Int { 0 }
"#,
        )
        .unwrap();
        let bad_prog = taut_pkg::load_package(
            &tmp.join("main_bad_attr.taut"),
            taut_pkg::LoadMode::Production,
        )
        .expect("bad_attr test must parse");
        let bad_rep = check_program(&bad_prog);
        // Transitive directory-package `pub import` re-export chain (`dirpkg -> extpkg -> dirpkg_facade -> internal/core`).
        let _ = std::fs::create_dir_all(tmp.join("dirpkg"));
        let _ = std::fs::create_dir_all(tmp.join("dirpkg_facade"));
        let _ = std::fs::create_dir_all(tmp.join("extpkg"));
        std::fs::write(
            tmp.join("dirpkg_facade/facade.taut"),
            "pub import reexp.internal.core as core\n",
        )
        .unwrap();
        std::fs::write(
            tmp.join("extpkg/helper.taut"),
            "import reexp.dirpkg_facade as zf\n\n@zf.tagged(\"ext\")\npub pure fn ext_val() Int { 7 }\n",
        )
        .unwrap();
        std::fs::write(
            tmp.join("dirpkg/a_user.taut"),
            "import reexp.extpkg as helper\n\npub fn run_dir() Int { helper.ext_val() }\n",
        )
        .unwrap();
        let dir_prog = taut_pkg::load_package(
            &tmp.join("dirpkg/a_user.taut"),
            taut_pkg::LoadMode::Production,
        )
        .expect("multi-file directory pub import order-independence must load");
        let dir_rep = check_program(&dir_prog);
        assert!(
            dir_rep.ok,
            "sibling pub import must be visible regardless of filename order, got: {:?}",
            dir_rep.diagnostics
        );

        let _ = std::fs::remove_dir_all(&tmp);
        assert!(
            !bad_rep.ok && bad_rep.diagnostics.iter().any(|d| d.code == "E0216"),
            "non-pub import must NOT re-export `@api.hidden_tag`, got: {:?}",
            bad_rep.diagnostics
        );
    }


    #[test]
    fn pure_taut_evolve_and_verify_comptime_checks_validate_metadata_and_emit_inventory() {
        // 1. Valid `@evolve.schema` emits structured `evolve.schema_inventory` artifact with 0 errors.
        let valid_evolve = r#"
import std.evolve

@evolve.schema("billing.Invoice")
pub record Invoice {
    @evolve.field(1) id Int
    @evolve.field(2) cents Int
}
"#;
        let prog = parse(valid_evolve).expect("valid evolve parses");
        let rep = check_program(&prog);
        assert!(rep.ok, "valid evolve schema should pass, got: {:?}", rep.diagnostics);
        assert!(
            prog.comptime_artifacts
                .iter()
                .any(|(k, v)| k == "evolve.schema_inventory" && v.contains("Invoice")),
            "expected evolve.schema_inventory artifact, got: {:?}",
            prog.comptime_artifacts
        );

        // 2. Duplicate `@evolve.field(1)` slot and impure `@evolve.migration` caught at `taut check` time by pure-Taut std/evolve!
        let bad_evolve = r#"
import std.evolve

@evolve.schema("billing.Invoice")
pub record Invoice {
    @evolve.field(1) id Int
    @evolve.field(1) dup Int
}

@evolve.migration(entity = "Invoice", bogus_key = 1, down = missing_down)
pub fn impure_up(x Int) Int { x }
"#;
        let bad_ev_prog = parse(bad_evolve).expect("bad evolve parses");
        let bad_ev_rep = check_program(&bad_ev_prog);
        assert!(!bad_ev_rep.ok);
        let ev_msgs: Vec<&str> = bad_ev_rep
            .diagnostics
            .iter()
            .filter(|d| d.code == "E0901")
            .map(|d| d.message.as_str())
            .collect();
        assert!(
            ev_msgs.iter().any(|m| m.contains("duplicate `@evolve.field(1)`")),
            "expected duplicate slot error, got: {:?}",
            ev_msgs
        );
        assert!(
            ev_msgs.iter().any(|m| m.contains("must be declared `pure fn`")),
            "expected impure upgrade fn error, got: {:?}",
            ev_msgs
        );
        assert!(
            ev_msgs.iter().any(|m| m.contains("unknown `@evolve.migration` argument `bogus_key`")),
            "expected unknown migration key error, got: {:?}",
            ev_msgs
        );
        assert!(
            ev_msgs.iter().any(|m| m.contains("unknown `down` function `missing_down`")),
            "expected missing down fn error, got: {:?}",
            ev_msgs
        );

        // 3. Invalid `@verify.model_check` metadata caught immediately at `taut check` time by pure-Taut std/verify!
        let bad_mc = r#"
import std.verify

@verify.model_check(init = init_s, max_states = 0, fault_action = Drop, typo_opt = 1)
pub pure fn spec_bad() Bool { true }
"#;
        let bad_mc_prog = parse(bad_mc).expect("bad mc parses");
        let bad_mc_rep = check_program(&bad_mc_prog);
        assert!(!bad_mc_rep.ok);
        let mc_msgs: Vec<&str> = bad_mc_rep
            .diagnostics
            .iter()
            .filter(|d| d.code == "E0951")
            .map(|d| d.message.as_str())
            .collect();
        assert!(
            mc_msgs.iter().any(|m| m.contains("requires `events = <pure_fn>`")),
            "expected missing events error, got: {:?}",
            mc_msgs
        );
        assert!(
            mc_msgs.iter().any(|m| m.contains("`max_states`")),
            "expected max_states >= 1 error, got: {:?}",
            mc_msgs
        );
        assert!(
            mc_msgs.iter().any(|m| m.contains("`fault_action`")),
            "expected fault_action requires baseline error, got: {:?}",
            mc_msgs
        );
        assert!(
            mc_msgs.iter().any(|m| m.contains("unknown `@verify.model_check` argument `typo_opt`")),
            "expected unknown key error, got: {:?}",
            mc_msgs
        );
    }


    #[test]
    fn multi_var_if_else_if_phi_preserves_loop_invariant_and_stays_sound_on_seq_writes() {
        // Positive case: multi-variable `if / else if` + nested `if` inside verified while loop
        // (same pattern as `examples/dogfood/quant_backtest.taut`).
        let ok_src = r#"
pub fn run_sim(initial Int where self >= 0, n Int where self >= 0 && self <= 64) Int {
    var cash = initial
    var pos = 0
    var i = 0
    while i < n
        invariant 0 <= i && i <= n
        invariant cash >= 0
        invariant pos >= 0
        decreases n - i
    {
        let px = 100 + (i % 10)
        if pos == 0 && cash >= px {
            cash = cash - px
            pos = 1
        } else if pos == 1 {
            if px > 0 {
                cash = cash + px
            }
            pos = 0
        }
        i += 1
    }
    cash
}
"#;
        let ok_prog = parse(ok_src).expect("parse ok multi-var loop");
        let ok_rep = check_program(&ok_prog);
        assert!(
            ok_rep.ok,
            "multi-var if/else-if nested-if loop invariant should verify cleanly, got: {:?}",
            ok_rep.diagnostics
        );

        // Soundness negative control: `x = -1; y = x` inside `then` branch MUST NOT bind `y`
        // to pre-branch `x` (>= 0); it must fail closed and catch `invariant y >= 0` violation!
        let unsound_bait = r#"
pub fn bad_seq(n Int where self >= 1 && self <= 10) Int {
    var x = 5
    var y = 5
    var i = 0
    while i < n
        invariant 0 <= i && i <= n
        invariant x >= 0
        invariant y >= 0
        decreases n - i
    {
        if i == 0 {
            x = -1
            y = x
            x = 1
        }
        i += 1
    }
    y
}
"#;
        let bad_prog = parse(unsound_bait).expect("parse sequential write negative control");
        let bad_rep = check_program(&bad_prog);
        assert!(
            !bad_rep.ok && bad_rep.diagnostics.iter().any(|d| d.code == "E0432"),
            "sequential inter-var dependency `x = -1; y = x` must NOT unsoundly verify `y >= 0`, got: {:?}",
            bad_rep.diagnostics
        );
    }


    #[test]
    fn split_repo_exported_workspace_packages_are_independently_consumable_and_verifiable() {
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let members = taut_pkg::resolve_workspace_member_dirs(repo_root)
            .expect("resolve workspace members");
        assert!(members.len() >= 4);

        let tmp = std::env::temp_dir().join(format!(
            "taut_split_consumer_e2e_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        let exported = tmp.join("exported");
        for m in &members {
            let folder = m.file_name().unwrap();
            let dst = exported.join(folder);
            let (pkg_name, locked, digest) =
                taut_pkg::export_standalone_package_repo(m, &dst)
                    .expect("standalone repo export must succeed");
            assert!(!pkg_name.is_empty() && locked >= 1 && digest.len() == 64);
            let verified = taut_pkg::verify_lockfile(&dst)
                .expect("exported standalone repo lockfile must verify");
            assert!(verified >= 1);
            let audit = taut_pkg::audit_package(&dst).expect("audit_package must succeed");
            assert!(
                audit.errors.is_empty(),
                "exported standalone repo `{}` failed publish audit: {:?}",
                pkg_name,
                audit.errors
            );
        }

        // Build an outside consumer application importing ALL 4 exported standalone repos via path deps!
        let consumer = tmp.join("outside_consumer");
        std::fs::create_dir_all(&consumer).unwrap();
        std::fs::write(
            consumer.join("taut.toml"),
            format!(
                "[package]\nname = \"outside_consumer\"\nversion = \"0.2.0\"\n\n\
                 [dependencies.taut_ai]\npath = \"{}\"\n\n\
                 [dependencies.taut_web]\npath = \"{}\"\n\n\
                 [dependencies.taut_desktop]\npath = \"{}\"\n\n\
                 [dependencies.taut_game]\npath = \"{}\"\n",
                exported.join("taut-ai").display(),
                exported.join("taut-web").display(),
                exported.join("taut-desktop").display(),
                exported.join("taut-game").display(),
            ),
        )
        .unwrap();
        std::fs::write(
            consumer.join("main.taut"),
            r#"
import taut_ai
import taut_web
import taut_desktop
import taut_game

pub fn main() Int {
    let smem = taut_ai.tile_shared_bytes(16, 16, 16, 4)
    let ep = taut_web.endpoint_health()
    let sess = taut_desktop.desktop_app_session_new("Demo")
    let cell = taut_game.spatial_cell_index(2, 3, 8)
    smem + cell + ep.status + len(sess.config.title)
}
"#,
        )
        .unwrap();

        let prog = taut_pkg::load_package(
            &consumer.join("main.taut"),
            taut_pkg::LoadMode::Production,
        )
        .expect("outside consumer importing all 4 exported standalone repos must load");
        let rep = check_program(&prog);
        let _ = std::fs::remove_dir_all(&tmp);
        assert!(
            rep.ok,
            "outside consumer importing exported taut-ai/web/desktop/game must verify cleanly, got: {:?}",
            rep.diagnostics
        );
    }


    #[test]
    fn send_boundary_rejects_mutated_outer_var_cell_and_nested_ptr_across_spawns() {
        // 1. Mutating an outer `var` inside `thread_spawn` / `task_spawn` boxes into non-Send `Cell` -> E0611
        let bad_mut_thread = r#"
pub fn main() Int {
    var count = 0
    let t = thread_spawn(|| {
        count = count + 1
        count
    })
    thread_join(t)
}
"#;
        let rep = check_program(&taut_syntax::parse(bad_mut_thread).unwrap());
        assert!(
            !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0611"),
            "expected E0611 for mutated outer var in thread_spawn, got: {:?}",
            rep.diagnostics
        );

        let bad_mut_task = r#"
pub fn main() Int {
    var count = 0
    let h = task_spawn(|| {
        count += 1
        count
    })
    task_join(h)
}
"#;
        let rep2 = check_program(&taut_syntax::parse(bad_mut_task).unwrap());
        assert!(
            !rep2.ok && rep2.diagnostics.iter().any(|d| d.code == "E0611"),
            "expected E0611 for mutated outer var in task_spawn, got: {:?}",
            rep2.diagnostics
        );

        // 2. Explicit `Cell[Int]` or nested record containing `Cell[Int]` -> E0611 (even in unsafe)
        let bad_cell = r#"
pub record Holder {
    c Cell[Int]
}
pub fn bad_send(h Holder) Int {
    let t = thread_spawn(|| {
        discard h
        1
    })
    thread_join(t)
}
"#;
        let rep3 = check_program(&taut_syntax::parse(bad_cell).unwrap());
        assert!(
            !rep3.ok && rep3.diagnostics.iter().any(|d| d.code == "E0611"),
            "expected E0611 for nested Cell[Int] capture in thread_spawn, got: {:?}",
            rep3.diagnostics
        );

        // 3. Nested raw pointer in record captured by `task_spawn` outside `unsafe` -> E0810
        let bad_ptr = r#"
pub record PtrBox {
    p Ptr[Int]
}
pub fn bad_ptr_send(b PtrBox) Int {
    let h = task_spawn(|| {
        discard b
        1
    })
    task_join(h)
}
"#;
        let rep4 = check_program(&taut_syntax::parse(bad_ptr).unwrap());
        assert!(
            !rep4.ok && rep4.diagnostics.iter().any(|d| d.code == "E0810"),
            "expected E0810 for nested Ptr[Int] capture in task_spawn, got: {:?}",
            rep4.diagnostics
        );

        // 4. Positive control: immutable MVS capture + AtomicInt / Mutex / bounded Channel are Send!
        let good_send = r#"
pub fn main() Int {
    let a = atomic_new(0)
    let ch = chan_bounded[Int](2)
    let base = 40
    let h = task_spawn(|| {
        atomic_fetch_add(a, base, 4)
        discard chan_try_send(ch, 2)
        1
    })
    discard task_join(h)
    atomic_load(a, 4)
}
"#;
        let rep5 = check_program(&taut_syntax::parse(good_send).unwrap());
        assert!(
            rep5.ok,
            "valid Send captures (AtomicInt, Channel, Int) must pass: {:?}",
            rep5.diagnostics
        );
    }


    #[test]
    fn overflow_rc_mask_allows_rc_fields_beyond_slot_64_and_send_checks_async_scope() {
        // 1. 70-field record with RC fields at slots 0, 63, 64, and 69 -> now supported via overflow RC bitmap!
        let mut wide_fields = String::new();
        wide_fields.push_str("    head_rc Text\n");
        for i in 1..63 {
            wide_fields.push_str(&format!("    f{} Int\n", i));
        }
        wide_fields.push_str("    edge_rc Text\n");
        wide_fields.push_str("    overflow_rc Text\n");
        for i in 65..69 {
            wide_fields.push_str(&format!("    s{} Int\n", i));
        }
        wide_fields.push_str("    tail_rc List[Int]\n");
        let wide_src = format!("pub record WideOverflowRecord {{\n{}}}\n", wide_fields);
        let rep_wide = check_program(&taut_syntax::parse(&wide_src).unwrap());
        assert!(
            rep_wide.ok,
            "overflow RC bitmap must allow RC fields at slots >=64: {:?}",
            rep_wide.diagnostics
        );

        // 2. AsyncScope.spawn_async enforces static Send/Cell E0611 check across concurrent boundary!
        let bad_async_scope = r#"
pub record AsyncScope {
    id Int
}
impl AsyncScope {
    pub fn spawn_async(inout self, f fn() Int) {}
}
pub fn bad_async_send(c Cell[Int]) {
    var s = AsyncScope { id = 0 }
    s.spawn_async(|| {
        discard c
        1
    })
}
"#;
        let rep_bad_async = check_program(&taut_syntax::parse(bad_async_scope).unwrap());
        assert!(
            !rep_bad_async.ok
                && rep_bad_async.diagnostics.iter().any(|d| d.code == "E0611"),
            "expected E0611 for Cell[Int] capture in AsyncScope.spawn_async, got: {:?}",
            rep_bad_async.diagnostics
        );
    }


    #[test]
    fn pure_taut_mem_and_ffi_comptime_checks_validate_and_emit_artifacts() {
        let root_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let load_inline = |name: &str, src: &str| {
            let fake = root_dir.join(format!("examples/dast_mini/__{}.taut", name));
            let mut ov = std::collections::BTreeMap::new();
            ov.insert(fake.clone(), src.to_string());
            taut_pkg::load_package_with_overlays(
                &fake,
                taut_pkg::LoadMode::Production,
                &std::collections::BTreeMap::new(),
                &ov,
            )
            .unwrap()
        };

        // 1. Positive control: valid @mem.no_heap, @mem.arena, @ffi.repr(C), @ffi.align(16), @ffi.export
        let good_src = r#"
import std.mem
import std.ffi

@ffi.repr(C)
@ffi.align(16)
pub record AlignedHeader {
    magic Int
    flags Int
}

@mem.no_heap
pub fn fast_add(a Int, b Int) Int {
    a + b
}

@mem.arena
pub fn scratch_list() Int {
    let xs = [1, 2, 3]
    len(xs)
}

@ffi.export
pub fn exported_fn(x Int) Int {
    x + 1
}
"#;
        let p_good = load_inline("p2_mem_ffi_good", good_src);
        let r_good = check_program(&p_good);
        assert!(r_good.ok, "valid @mem/@ffi must pass: {:?}", r_good.diagnostics);
        assert!(
            p_good.comptime_artifacts.contains_key("mem.contracts"),
            "expected mem.contracts artifact, got: {:?}",
            p_good.comptime_artifacts
        );
        assert!(
            p_good.comptime_artifacts.contains_key("ffi.metadata"),
            "expected ffi.metadata artifact, got: {:?}",
            p_good.comptime_artifacts
        );

        // 2. Negative control: conflicting @mem.no_heap + @mem.arena -> E0704
        let bad_mem = r#"
import std.mem

@mem.no_heap
@mem.arena
pub fn conflict_fn() Int { 1 }
"#;
        let r_bad_mem = check_program(&load_inline("p2_mem_conflict", bad_mem));
        assert!(
            !r_bad_mem.ok && r_bad_mem.diagnostics.iter().any(|d| d.code == "E0704"),
            "expected E0704 for conflicting @mem.no_heap + @mem.arena, got: {:?}",
            r_bad_mem.diagnostics
        );

        // 3. Negative control: non-power-of-2 @ffi.align(12) -> E0806
        let bad_align = r#"
import std.ffi

@ffi.repr(C)
@ffi.align(12)
pub record BadAlign {
    x Int
}
"#;
        let r_bad_align = check_program(&load_inline("p2_ffi_bad_align", bad_align));
        assert!(
            !r_bad_align.ok && r_bad_align.diagnostics.iter().any(|d| d.code == "E0806"),
            "expected E0806 for @ffi.align(12), got: {:?}",
            r_bad_align.diagnostics
        );

        // 4. Negative control: empty @ffi.link("") -> E0807
        let bad_link = r#"
import std.ffi

@ffi.link("")
pub fn empty_link_fn() Int { 1 }
"#;
        let r_bad_link = check_program(&load_inline("p2_ffi_bad_link", bad_link));
        assert!(
            !r_bad_link.ok && r_bad_link.diagnostics.iter().any(|d| d.code == "E0807"),
            "expected E0807 for @ffi.link(\"\"), got: {:?}",
            r_bad_link.diagnostics
        );
    }


    #[test]
    fn l0_float_interval_propagation_discharges_pure_fn_summaries_and_stays_fail_closed() {
        // 1. Positive control: pure fn float body unfolding (`clamp01`) & explicit `ensures`
        //    propagate finite intervals `[lo, hi]` directly in L0 (0 L1 SMT FP proofs needed!).
        let good_src = r#"
pub type UnitFloat = Float where is_finite(self) && self >= 0.0 && self <= 1.0

pub pure fn clamp01(x Float where is_finite(self)) Float {
    if x < 0.0 {
        0.0
    } else if x > 1.0 {
        1.0
    } else {
        x
    }
}

pub pure fn bounded_score(x Float where is_finite(self)) Float
    ensures result >= 0.0 && result <= 10.0
{
    clamp01(x) * 10.0
}

pub fn normalize_pipeline(raw Float where is_finite(self)) UnitFloat {
    let c = clamp01(raw)
    let s = bounded_score(raw)
    let avg = (c + s / 10.0) * 0.5
    avg
}
"#;
        let rep_good = check_program(&taut_syntax::parse(good_src).unwrap());
        assert!(
            rep_good.ok,
            "L0 float interval propagation should prove normalize_pipeline: {:?}",
            rep_good.diagnostics
        );
        let l0_count = rep_good
            .proofs
            .iter()
            .filter(|p| p.tier == taut_verify::ProofTier::L0Fast)
            .count();
        let l1_count = rep_good
            .proofs
            .iter()
            .filter(|p| p.tier == taut_verify::ProofTier::L1Smt)
            .count();
        assert!(
            l0_count > 0 && l1_count == 0,
            "expected all finite float interval obligations discharged in L0 without Z3 FP (L0={}, L1={}): {:?}",
            l0_count,
            l1_count,
            rep_good.proofs
        );

        // 2. Negative control (Fail-Closed on potential NaN): `raw` is NOT proved finite,
        //    so `clamp01_unchecked(raw)` MUST NOT be proved finite/in-[0.0, 1.0]!
        let bad_nan_src = r#"
pub type UnitFloat = Float where is_finite(self) && self >= 0.0 && self <= 1.0

pub pure fn clamp01_unchecked(x Float) Float {
    if x < 0.0 {
        0.0
    } else if x > 1.0 {
        1.0
    } else {
        x
    }
}

pub fn bad_nan_pipeline(raw Float) UnitFloat {
    clamp01_unchecked(raw)
}
"#;
        let rep_bad = check_program(&taut_syntax::parse(bad_nan_src).unwrap());
        assert!(
            !rep_bad.ok,
            "unproved-finite float returning from clamp01_unchecked MUST be rejected (NaN leaks through else branch!)"
        );
    }


    #[test]
    fn pr98_formal_type_contract_fusion_end_to_end() {
        // 1. Value-expression `if`, pure-LIA constant bitwise `>>` & `&`, monotonic variable-step
        //    loop synthesis, and De Morgan early-return premise splitting.
        let good_src = r#"
pub record SizedBag {
    xs List[Int]
    n Int
    where len(xs) == n && n >= 0
}

pub pure fn bag_empty() SizedBag {
    SizedBag { xs = [], n = 0 }
}

pub pure fn bag_zeros(k Int) SizedBag
    requires k >= 0
{
    SizedBag { xs = list_filled(k, 0), n = k }
}

pub fn bag_push(inout self SizedBag, v Int) {
    mutate self {
        self.xs = push(self.xs, v)
        self.n = self.n + 1
    }
}

pub fn bag_pop(inout self SizedBag)
    requires self.n > 0
{
    mutate self {
        self.xs = list_pop_shrink(self.xs)
        self.n = self.n - 1
    }
}

pub fn branchless_search_step(xs List[Int], target Int) Int
    requires len(xs) >= 1 && len(xs) <= 1000000
    ensures result >= 0 && result <= len(xs)
{
    var lo = 0
    var hi = len(xs)
    while lo < hi
        invariant lo >= 0 && hi <= len(xs) && lo <= hi
        decreases hi - lo
    {
        let mid = lo + ((hi - lo) >> 1)
        let v = xs[mid]
        lo = if v < target { mid + 1 } else { lo }
        hi = if v < target { hi } else { mid }
    }
    lo
}

pub pure fn mask32_index(table List[Int], x Int) Int
    requires len(table) == 32
{
    let idx = x & 31
    table[idx]
}

pub fn sieve_mark_step(limit Int, p Int) Int
    requires limit >= 4 && limit <= 1000000 && p >= 2 && p * p <= limit
{
    var flags = list_filled(limit + 1, 1)
    var m = p * p
    while m <= limit {
        flags[m] = 0
        m = m + p
    }
    flags[limit]
}

pub pure fn opaque_check(x Int) Bool {
    x == 999
}

pub fn demorgan_guard_index(xs List[Int], i Int) Int
    requires len(xs) == 10 && i >= 0
{
    if opaque_check(i) || i >= 10 {
        return 0
    }
    xs[i]
}
"#;
        let rep_good = check_program(&taut_syntax::parse(good_src).expect("parse good_src"));
        assert!(
            rep_good.ok,
            "PR #98 formal fusion suite must verify cleanly, got: {:?}",
            rep_good.diagnostics
        );

        // 2. Fail-Closed negative control on record `where len(xs) == n` construction.
        let bad_ctor_src = r#"
pub record SizedBag {
    xs List[Int]
    n Int
    where len(xs) == n
}

pub pure fn bad_bag() SizedBag {
    SizedBag { xs = [10, 20], n = 1 }
}
"#;
        let rep_bad_ctor = check_program(&taut_syntax::parse(bad_ctor_src).expect("parse bad_ctor"));
        assert!(
            !rep_bad_ctor.ok && rep_bad_ctor.diagnostics.iter().any(|d| d.code == "E0414"),
            "mismatched len(xs) vs n in RecordLit MUST fail closed with E0414, got: {:?}",
            rep_bad_ctor.diagnostics
        );

        // 3. Fail-Closed negative control on `mutate` violating `where len(xs) == n` + clean counterexample.
        let bad_mutate_src = r#"
pub record SizedBag {
    xs List[Int]
    n Int
    where len(xs) == n
}

pub fn bad_push(inout self SizedBag, v Int) {
    mutate self {
        self.xs = push(self.xs, v)
    }
}
"#;
        let rep_bad_mut = check_program(&taut_syntax::parse(bad_mutate_src).expect("parse bad_mut"));
        assert!(
            !rep_bad_mut.ok && rep_bad_mut.diagnostics.iter().any(|d| d.code == "E0421"),
            "pushing to self.xs without incrementing self.n MUST fail closed with E0421, got: {:?}",
            rep_bad_mut.diagnostics
        );
        let ce_diag = rep_bad_mut
            .diagnostics
            .iter()
            .find(|d| d.code == "E0421")
            .unwrap();
        for key in ce_diag.counterexample.keys() {
            assert!(
                !key.starts_with("__ssa_") && !key.starts_with("__up_") && !key.starts_with("__len__"),
                "counterexample leaked raw internal temp `{}`: {:?}",
                key,
                ce_diag.counterexample
            );
        }
    }


    #[test]
    fn zero_annotation_countdown_loops_and_farkas_kernel_audit_and_compound_nsw() {
        // Ordinary idiomatic countdown loops & compound assignments with ZERO formal annotations:
        // 1. `var i = len(xs) - 1; while i >= 0 { ... xs[i] ...; i -= 1 }` -> automatic bounds elision + Farkas audit
        // 2. `var j = len(xs); while j > 0 { j -= 1; ... xs[j] ... }` -> automatic bounds elision
        // 3. `c.count += 1` inside `if c.count < c.cap` -> automatic compound overflow-free proof (`nsw`)
        let src = r#"
pub record Counter {
    count Int
    cap Int
    where count >= 0
    where count <= cap
}

pub pure fn reverse_sum_post_dec(xs List[Int]) Int {
    var acc = 0
    var i = len(xs) - 1
    while i >= 0 {
        acc = acc + xs[i]
        i -= 1
    }
    acc
}

pub pure fn reverse_sum_pre_dec(xs List[Int]) Int {
    var acc = 0
    var j = len(xs)
    while j > 0 {
        j -= 1
        acc = acc + xs[j]
    }
    acc
}

pub pure fn bump_counter(inout c Counter) {
    if c.count < c.cap {
        mutate c {
            c.count += 1
        }
    }
}
"#;
        let rep = check_program(&parse(src).expect("parse zero-annotation countdown test"));
        assert!(
            rep.ok,
            "expected zero-annotation countdown loops and compound field += to verify cleanly: {:?}",
            rep.diagnostics
        );
        assert!(
            rep.summary.bounds_checks_elided >= 2,
            "expected BOTH countdown loop accesses `xs[i]` and `xs[j]` to be automatically bounds-proved with zero annotations, got summary={:?}",
            rep.summary
        );
        assert!(
            rep.summary.farkas_kernel_audited >= 1,
            "expected minimal-TCB FarkasUnsat kernel to audit at least 1 bounds obligation, got summary={:?}",
            rep.summary
        );
        assert!(
            rep.summary.overflow_free_ops >= 2,
            "expected compound assignments `i -= 1`, `j -= 1`, and `c.count += 1` to be proved overflow-free, got summary={:?}",
            rep.summary
        );
        assert!(
            rep.summary.zero_annotation_proofs >= rep.summary.bounds_checks_elided + rep.summary.overflow_free_ops,
            "expected zero_annotation_proofs to aggregate automatic safety facts: {:?}",
            rep.summary
        );
    }


    #[test]
    fn zero_annotation_multi_hop_dbm_diff_aliases_midpoint_and_farkas_bundle_export() {
        let src = r#"
pub pure fn sort_network_head(xs List[Int], lo Int, hi Int) Int {
    let n = len(xs)
    if lo < 0 || hi >= n || hi <= lo {
        return 0
    }
    let m = hi - lo + 1
    if m == 2 { return xs[lo] + xs[lo + 1] }
    if m == 3 { return xs[lo] + xs[lo + 2] }
    if m == 4 { return xs[lo] + xs[lo + 3] }
    if m == 5 { return xs[lo] + xs[lo + 4] }
    if m == 6 { return xs[lo] + xs[lo + 5] }
    if m == 7 { return xs[lo] + xs[lo + 6] }
    // Here `m >= 8`, so `lo + 7 <= hi < n == len(xs)` purely in L0 + FarkasUnsat!
    xs[lo] + xs[lo + 1] + xs[lo + 7]
}

pub pure fn bsearch_mid_probe(xs List[Int], lo Int, hi Int, denom Int) Int {
    let n = len(xs)
    if lo < 0 || hi > n || lo >= hi || denom <= 0 {
        return 0
    }
    let mid1 = lo + (hi - lo) / 2
    let mid2 = (lo + hi) >> 1
    (xs[mid1] + xs[mid2]) / denom
}
"#;
        let prog = parse(src).expect("parse multi-hop DBM + midpoint test");
        taut_verify::begin_proof_recording();
        let rep = check_program(&prog);
        let smt_certs = taut_verify::end_proof_recording();
        assert!(rep.ok, "expected clean verification: {:?}", rep.diagnostics);
        assert_eq!(
            rep.summary.l1_smt_proofs, 0,
            "expected ALL sort-network offset bounds, midpoints, and div!=0 to discharge in L0 (0 Z3), got summary={:?}",
            rep.summary
        );
        assert!(
            rep.summary.bounds_checks_elided >= 17,
            "expected all 17 bounds accesses in sort_network_head + bsearch_mid_probe elided, got {:?}",
            rep.summary
        );
        assert!(
            rep.summary.farkas_kernel_audited >= 18,
            "expected FarkasUnsat kernel to audit bounds, nsw, and nonzero div obligations, got {:?}",
            rep.summary
        );
        assert!(
            rep.kernel_witnesses.len() >= 18,
            "expected concrete FarkasUnsat witnesses recorded during proof recording, got {}",
            rep.kernel_witnesses.len()
        );

        // Export & verify bundle purely via minimal-TCB kernel (`--solver kernel`), then verify tamper rejection!
        let dir = std::env::temp_dir().join(format!(
            "taut_c1_farkas_bundle_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let exported = taut_verify::export_kernel_proof_bundle_with_witnesses(
            &dir,
            &rep.proofs,
            &smt_certs,
            &rep.kernel_witnesses,
        )
        .expect("export kernel proof bundle with Farkas witnesses");
        assert!(exported >= rep.kernel_witnesses.len());

        let raw = std::fs::read_to_string(dir.join("kernel_proofs.json")).unwrap();
        let bundle: taut_verify::KernelProofBundle = serde_json::from_str(&raw).unwrap();
        let farkas_certs = bundle
            .certificates
            .iter()
            .filter(|c| c.tier == "L0-FarkasKernel")
            .count();
        assert!(
            farkas_certs >= 18,
            "expected >=18 exported L0-FarkasKernel certs, got {}",
            farkas_certs
        );

        let audit = taut_verify::verify_kernel_proof_bundle_dir(&dir).expect("kernel audit");
        assert!(audit.ok, "kernel audit must pass: {:?}", audit);
        assert_eq!(audit.verified, bundle.count);

        // Tamper with a Farkas witness RHS and recompute SHA-256 -> mathematical verifier must still fail closed!
        let mut tampered = bundle.clone();
        let fc = tampered
            .certificates
            .iter_mut()
            .find(|c| c.tier == "L0-FarkasKernel")
            .unwrap();
        if let taut_verify::KernelRule::FarkasUnsat { ref mut constraints, .. } = fc.steps[0] {
            constraints[0].rhs = constraints[0].rhs.saturating_add(1_000_000);
        }
        fc.sha256 = taut_verify::compute_kernel_cert_sha256(&fc.obligation, &fc.tier, &fc.steps);
        std::fs::write(
            dir.join("kernel_proofs.json"),
            serde_json::to_string_pretty(&tampered).unwrap(),
        )
        .unwrap();
        let bad_audit = taut_verify::verify_kernel_proof_bundle_dir(&dir).expect("tampered audit");
        assert!(
            !bad_audit.ok,
            "tampered FarkasUnsat witness (even with recomputed SHA-256) must fail closed!"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }


    #[test]
    fn soundness_negative_controls_diff_alias_invalidation_off_by_one_and_shl_wrap() {
        // 1. Off-by-one `xs[lo + 8]` when `m == 8` (only `lo..=lo+7` is valid) MUST NOT be elided!
        // 2. Mutating `hi = lo` after `let m = hi - lo + 1` MUST invalidate `diff_aliases`!
        // 3. Midpoint `(lo + hi) / 2` when `lo <= hi` (possibly `lo == hi == len(xs)`) MUST NOT elide `xs[mid]`!
        let src = r#"
pub pure fn off_by_one_m8(xs List[Int], lo Int, hi Int) Int {
    let n = len(xs)
    if lo < 0 || hi >= n || hi <= lo {
        return 0
    }
    let m = hi - lo + 1
    if m == 8 {
        return xs[lo + 8]
    }
    0
}

pub pure fn mutated_lo_invalidates_alias(xs List[Int], lo_in Int, hi Int) Int {
    let n = len(xs)
    var lo = lo_in
    if lo < 0 || hi >= n || hi <= lo {
        return 0
    }
    let m = hi - lo + 1
    if m >= 8 {
        lo = hi
        return xs[lo + 7]
    }
    0
}

pub pure fn mutated_m_invalidates_alias(xs List[Int], lo Int, hi Int) Int {
    let n = len(xs)
    if lo < 0 || hi >= n || hi <= lo {
        return 0
    }
    var m = hi - lo + 1
    m = 10
    if m >= 8 {
        return xs[lo + 7]
    }
    0
}

pub pure fn equal_bounds_midpoint_oob(xs List[Int], lo Int, hi Int) Int {
    let n = len(xs)
    if lo < 0 || hi > n || lo > hi {
        return 0
    }
    let mid = lo + (hi - lo) / 2
    xs[mid]
}
"#;
        let rep = check_program(&parse(src).expect("parse negative controls"));
        assert!(rep.ok, "well-typed negative controls should compile (keeping runtime bounds checks): {:?}", rep.diagnostics);
        assert_eq!(
            rep.summary.bounds_checks_elided, 0,
            "SOUNDNESS VIOLATION: off-by-one `xs[lo + 8]`, mutated-alias `xs[lo + 7]`, or `lo == hi == n` midpoint was falsely elided! summary={:?}",
            rep.summary
        );

        // 4. `x << 2` for unconstrained `x` can wrap 64-bit unsigned mod 2^64, so `x << 2 == x * 4` MUST be rejected!
        let shl_unsound = r#"
pub pure fn bad_shl_claim(x Int) Int
    requires x >= 0
    ensures result == x * 4
{
    x << 2
}
"#;
        let shl_rep = check_program(&parse(shl_unsound).expect("parse shl wrap test"));
        assert!(
            !shl_rep.ok,
            "SOUNDNESS VIOLATION: unconstrained `x << 2` must NOT prove `x * 4` without upper bound!"
        );
    }


    #[test]
    fn round7_p0_combinators_for_contracts_record_match_where_effects_dup_impl_and_record_update_ensures() {
        // 1. Positive suite: zero-import combinators, `for` invariant/decreases, `.enumerate()`,
        //    `match` record pattern, `RecordUpdate` `..base` ensures, `type_param_where`,
        //    `TypeExpr::Fn` effects, and comptime `TextBuilder`.
        let pos_src = r#"
pub record Point {
    x Int
    y Int
}

pub record Packet {
    tag Int
    label Text
    size Int
}

pub pure fn with_x(p Point, nx Int) Point
    ensures result.x == nx && result.y == p.y
{
    Point { x = nx, ..p }
}

pub pure fn sum_upto(n Int) Int
    requires n >= 0 && n <= 100
    ensures result >= 0
{
    var acc = 0
    for i in 0..n
        invariant acc >= 0 && acc >= i
        decreases n - i
    {
        acc = acc + 1
    }
    acc
}

pub pure fn enum_sum(xs List[Int]) Int {
    var total = 0
    for (i, x) in xs.enumerate() {
        total = total + i + x
    }
    total
}

pub pure fn classify_packet(p Packet) Int {
    match p {
        Packet { tag = 42, size, .. } => size * 2
        Packet { tag = 1, label = "ok", size } => size
        Packet { tag, .. } => tag
    }
}

pub pure fn combinators_zero_import(xs List[Int], opt Option[Int], res Result[Int, Text]) Int {
    let ys = xs.filter(|x| x > 0).map(|x| x * 2)
    let total = ys.fold(0, |a, b| a + b)
    let has_big = ys.any(|x| x > 10)
    let all_pos = ys.all(|x| x > 0)
    let ov = opt
        .filter(|x| x > 0)
        .map(|x| x + 1)
        .and_then(|x| Some(x * 2))
        .or_else(|| Some(5))
        .unwrap_or_else(|| 0)
    let rv = res
        .map(|x| x + 10)
        .map_err(|e| e ++ "!")
        .and_then(|x| Ok(x * 2))
        .or_else(|_| Ok(3))
        .unwrap_or_else(|_| 0)
    if has_big && all_pos { total + ov + rv } else { ov + rv }
}

pub pure fn positive_dim[N Int where N > 0]() Int
    ensures result > 0
{
    N
}

pub record SizedVec[N Int where N > 0] {
    data List[Int]
}

pub fn use_valid_const_where(v SizedVec[4]) Int {
    positive_dim[4]() + len(v.data)
}

pub fn run_effectful(f fn(Int) Int / io[Stdio], x Int) Int / io[Stdio] {
    f(x)
}

comptime {
    var tb = TextBuilder.new()
    tb.push("pub pure fn ct_generated_magic() Int { ")
    tb.push_line("777 }")
    if tb.len() > 0 && !tb.is_empty() {
        tb.finish()
    } else {
        ""
    }
}

pub pure fn call_ct_generated() Int {
    ct_generated_magic()
}
"#;
        let mut pos_prog = parse(pos_src).expect("parse round7 positive");
        taut_syntax::expand_comptime_and_macros(&mut pos_prog).expect("expand comptime TextBuilder");
        let pos_rep = check_program(&pos_prog);
        assert!(
            pos_rep.ok,
            "round7 P0 positive suite failed: {:?}",
            pos_rep.diagnostics
        );
        // Verify `TypeExpr::Fn` actually retained `/ io[Stdio]` in AST!
        let run_eff_fn = pos_prog
            .items
            .iter()
            .find_map(|it| match it {
                taut_syntax::Item::Fn(f) if f.name == "run_effectful" => Some(f),
                _ => None,
            })
            .expect("run_effectful present");
        match &run_eff_fn.params[0].ty {
            taut_syntax::TypeExpr::Fn { effects, .. } => {
                assert_eq!(
                    effects,
                    &vec!["io[Stdio]".to_string()],
                    "TypeExpr::Fn must retain effect annotations"
                );
            }
            other => panic!("expected TypeExpr::Fn, got {:?}", other),
        }

        // 2. Negative control: `for` invariant base-case failure -> E0431
        let bad_for_base = r#"
pub pure fn bad_base(n Int) Int requires n >= 0 {
    var acc = -1
    for i in 0..n invariant acc >= 0 {
        acc = acc + 1
    }
    acc
}
"#;
        let rep = check_program(&parse(bad_for_base).expect("parse bad_for_base"));
        assert!(
            !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0431"),
            "expected E0431 for broken `for` invariant base case: {:?}",
            rep.diagnostics
        );

        // 3. Negative control: `for` invariant inductive-step failure -> E0432
        let bad_for_step = r#"
pub pure fn bad_step(n Int) Int requires n >= 0 {
    var acc = 0
    for i in 0..n invariant acc >= 0 {
        acc = acc - 1
    }
    acc
}
"#;
        let rep = check_program(&parse(bad_for_step).expect("parse bad_for_step"));
        assert!(
            !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0432"),
            "expected E0432 for broken `for` invariant inductive step: {:?}",
            rep.diagnostics
        );

        // 4. Negative control: `for` decreases non-decreasing -> E0433
        let bad_for_dec = r#"
pub pure fn bad_dec(n Int) Int requires n >= 0 {
    var acc = 0
    for i in 0..n decreases i {
        acc = acc + 1
    }
    acc
}
"#;
        let rep = check_program(&parse(bad_for_dec).expect("parse bad_for_dec"));
        assert!(
            !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0433"),
            "expected E0433 for non-decreasing `for` decreases measure: {:?}",
            rep.diagnostics
        );

        // 5. Negative control: duplicate interface `impl` -> E0507
        let dup_impl = r#"
pub interface Greet { fn hi(self) Int }
pub record User { id Int }
impl Greet for User { fn hi(self) Int { self.id } }
impl Greet for User { fn hi(self) Int { self.id + 1 } }
"#;
        let rep = check_program(&parse(dup_impl).expect("parse dup_impl"));
        assert!(
            !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0507"),
            "expected E0507 for duplicate interface impl: {:?}",
            rep.diagnostics
        );

        // 6. Negative control: `match` record pattern unknown field & omitted field without `..` -> E0204
        let bad_rec_pat = r#"
pub record Pair { a Int, b Int }
pub pure fn f(p Pair) Int {
    match p {
        Pair { a, nope } => a
        Pair { a } => a
    }
}
"#;
        let rep = check_program(&parse(bad_rec_pat).expect("parse bad_rec_pat"));
        assert!(
            !rep.ok && rep.diagnostics.iter().filter(|d| d.code == "E0204").count() >= 2,
            "expected >=2 E0204 diagnostics for unknown & omitted record pattern fields: {:?}",
            rep.diagnostics
        );

        // 7. Negative control: pure fn invoking effectful `fn(Int) Int / io` -> E0601
        let bad_pure_eff = r#"
pub pure fn bad_pure(f fn(Int) Int / io, x Int) Int {
    f(x)
}
"#;
        let rep = check_program(&parse(bad_pure_eff).expect("parse bad_pure_eff"));
        assert!(
            !rep.ok && rep.diagnostics.iter().any(|d| d.code == "E0601"),
            "expected E0601 when pure fn calls effectful fn value: {:?}",
            rep.diagnostics
        );

        // 8. Negative control: `type_param_where` violation on fn & record -> E0505
        let bad_where = r#"
pub pure fn pos_dim[N Int where N > 0]() Int { N }
pub record NonEmpty[N Int where N > 0] { x Int }
pub fn main(v NonEmpty[0]) Int {
    pos_dim[0]() + v.x
}
"#;
        let rep = check_program(&parse(bad_where).expect("parse bad_where"));
        assert!(
            !rep.ok && rep.diagnostics.iter().filter(|d| d.code == "E0505").count() >= 2,
            "expected >=2 E0505 diagnostics for violated inline type_param_where: {:?}",
            rep.diagnostics
        );
    }


    #[test]
    fn batch_b_pub_pkg_visibility_and_std_intrinsic_firewall_and_oop_surface() {
        // 1. Minimal core builtins: strictly 10 items (is_finite moved to Float.is_finite())
        let core = core_builtin_names();
        assert_eq!(core.len(), 10, "expected 10 core builtins, got {:?}", core);
        assert!(
            taut_verify::is_firewalled_std_intrinsic("list_filled")
                && taut_verify::is_firewalled_std_intrinsic("bytes_new")
                && taut_verify::is_firewalled_std_intrinsic("sys_env")
                && taut_verify::is_firewalled_std_intrinsic("int_to_text")
                && !taut_verify::is_firewalled_std_intrinsic("print")
                && !taut_verify::is_firewalled_std_intrinsic("gpu_global_id_x")
                && !taut_verify::is_firewalled_std_intrinsic("yield_val"),
            "StdIntrinsic firewall classification mismatch"
        );

        // 2. Unsupported visibility syntax `pub(foo)` rejected at parse time
        assert!(parse("pub(foo) fn f() Int { 1 }\n").is_err(), "pub(foo) must fail parsing");

        // 3. `pub(pkg)` intra-package access SUCCEEDS; cross-package access FAILS with E0105!
        let pid = std::process::id();
        let ws = std::env::temp_dir().join(format!("taut_r8b_pub_pkg_{}", pid));
        let _ = std::fs::remove_dir_all(&ws);
        let pkg_a = ws.join("pkg_a");
        let pkg_b = ws.join("pkg_b");
        let pkg_c = ws.join("pkg_c");
        std::fs::create_dir_all(pkg_a.join("sub")).unwrap();
        std::fs::create_dir_all(&pkg_b).unwrap();
        std::fs::create_dir_all(&pkg_c).unwrap();
        std::fs::write(pkg_a.join("taut.toml"), "[package]\nname = \"pkg_a\"\nversion = \"0.1.0\"\n").unwrap();
        std::fs::write(
            pkg_a.join("sub").join("secret.taut"),
            "pub(pkg) pure fn pkg_secret(x Int) Int { x + 7 }\npub pure fn public_api(x Int) Int { pkg_secret(x) }\n",
        )
        .unwrap();
        std::fs::write(
            pkg_a.join("main.taut"),
            "import pkg_a.sub as secret\npub fn main() Int { secret.pkg_secret(35) }\n",
        )
        .unwrap();
        std::fs::write(
            pkg_b.join("taut.toml"),
            "[package]\nname = \"pkg_b\"\nversion = \"0.1.0\"\n\n[dependencies.pkg_a]\npath = \"../pkg_a\"\n",
        )
        .unwrap();
        std::fs::write(
            pkg_b.join("main.taut"),
            "import pkg_a.sub as secret\npub fn main() Int { secret.pkg_secret(1) }\n",
        )
        .unwrap();
        std::fs::write(
            pkg_c.join("taut.toml"),
            "[package]\nname = \"pkg_c\"\nversion = \"0.1.0\"\n\n[dependencies.pkg_a]\npath = \"../pkg_a\"\n",
        )
        .unwrap();
        std::fs::write(
            pkg_c.join("main.taut"),
            "import pkg_a.sub as secret\npub fn main() Int { secret.public_api(1) }\n",
        )
        .unwrap();

        let intra = taut_pkg::load_package(&pkg_a.join("main.taut"), taut_pkg::LoadMode::Production)
            .expect("intra-package pub(pkg) load must succeed");
        let intra_rep = check_program(&intra);
        assert!(intra_rep.ok, "intra-package pub(pkg) must verify: {:?}", intra_rep.diagnostics);

        let cross_ok = taut_pkg::load_package(&pkg_c.join("main.taut"), taut_pkg::LoadMode::Production)
            .expect("cross-package pub load must succeed");
        let cross_ok_rep = check_program(&cross_ok);
        assert!(cross_ok_rep.ok, "cross-package pub must verify: {:?}", cross_ok_rep.diagnostics);

        let cross_err = taut_pkg::load_package(&pkg_b.join("main.taut"), taut_pkg::LoadMode::Production);
        let has_e0105 = match cross_err {
            Err(msg) => msg.contains("E0105"),
            Ok(prog) => {
                let r = check_program(&prog);
                !r.ok && r.diagnostics.iter().any(|d| d.code == "E0105")
            }
        };
        assert!(has_e0105, "cross-package pub(pkg) access must fail with E0105");
        let _ = std::fs::remove_dir_all(&ws);

        // 4. `StdIntrinsic` firewall: rejected with E0217 outside `std/`, allowed inside `std/`
        let raw_src = r#"
pub fn f() Int {
    let xs = list_filled(4, 1)
    let b = bytes_new(8)
    let s = int_to_text(len(xs) + b.len())
    len(s)
}
"#;
        let mut user_prog = parse(raw_src).unwrap();
        user_prog.source_files = vec!["app/main.taut".into()];
        let user_rep = check_program(&user_prog);
        assert!(
            !user_rep.ok && user_rep.diagnostics.iter().filter(|d| d.code == "E0217").count() >= 3,
            "expected >=3 E0217 firewall diagnostics outside std/: {:?}",
            user_rep.diagnostics
        );

        let mut std_prog = parse(raw_src).unwrap();
        std_prog.source_files = vec!["std/internal/demo.taut".into()];
        let std_rep = check_program(&std_prog);
        assert!(
            std_rep.ok,
            "StdIntrinsic calls inside std/ must be allowed: {:?}",
            std_rep.diagnostics
        );

        // 5. Unsafe OOP pointer methods require `unsafe` (E0800)
        let bad_ptr = parse(r#"
pub fn bad(x Int) Int {
    let p = Ptr.of(x)
    p.read()
}
"#).unwrap();
        let bad_ptr_rep = check_program(&bad_ptr);
        assert!(
            !bad_ptr_rep.ok && bad_ptr_rep.diagnostics.iter().any(|d| d.code == "E0800"),
            "p.read() outside unsafe must emit E0800: {:?}",
            bad_ptr_rep.diagnostics
        );
    }


    #[test]
    fn round8_batch_c_patterns_labels_supertraits_from_index_and_dot_len_contracts() {
        // 1. Range & `@` binding interval narrowing (proves nonzero divisor `100 / n`!) + UInt8 exhaustiveness
        let ok_pat = parse(r#"
pub pure fn safe_div_by_range(x Int) Int {
    match x {
        n @ 1..=10 => 100 / n
        _ => 0
    }
}

pub pure fn byte_half(b UInt8) Int {
    match b {
        0..=127 => 0
        128..=255 => 1
    }
}
"#).unwrap();
        let ok_pat_rep = check_program(&ok_pat);
        assert!(ok_pat_rep.ok, "range/@ narrowing & UInt8 exhaustiveness failed: {:?}", ok_pat_rep.diagnostics);

        let bad_pat = parse(r#"
pub pure fn byte_gap(b UInt8) Int {
    match b {
        0..=127 => 0
        129..=255 => 1
    }
}
"#).unwrap();
        let bad_pat_rep = check_program(&bad_pat);
        assert!(
            !bad_pat_rep.ok && bad_pat_rep.diagnostics.iter().any(|d| d.code == "E0301" && d.message.contains("128")),
            "missing UInt8 byte 128 must trigger E0301 mentioning 128: {:?}",
            bad_pat_rep.diagnostics
        );

        // 2. Labeled loops: unknown label -> E0201; value break in while -> E0205
        let bad_lbl = parse(r#"
pub fn f() Int {
    'outer: while true {
        break 'missing
    }
    0
}
"#).unwrap();
        let bad_lbl_rep = check_program(&bad_lbl);
        assert!(
            !bad_lbl_rep.ok && bad_lbl_rep.diagnostics.iter().any(|d| d.code == "E0201"),
            "unknown break label must trigger E0201: {:?}",
            bad_lbl_rep.diagnostics
        );

        let bad_val_br = parse(r#"
pub fn f() Int {
    while true {
        break 42
    }
    0
}
"#).unwrap();
        let bad_val_br_rep = check_program(&bad_val_br);
        assert!(
            !bad_val_br_rep.ok && bad_val_br_rep.diagnostics.iter().any(|d| d.code == "E0205"),
            "value break in while must trigger E0205: {:?}",
            bad_val_br_rep.diagnostics
        );

        // 3. Interface supertraits: missing supertrait -> E0501; generic `T Sub` can call Super method!
        let ok_sup = parse(r#"
interface Base { pure fn id(self) Int }
interface Sub: Base { pure fn tag(self) Int }
record Item { v Int }
impl Base for Item { pure fn id(self) Int { self.v } }
impl Sub for Item { pure fn tag(self) Int { self.v + 1 } }
pub pure fn use_sub[T Sub](x T) Int { x.id() + x.tag() }
"#).unwrap();
        let ok_sup_rep = check_program(&ok_sup);
        assert!(ok_sup_rep.ok, "supertrait impl & bound failed: {:?}", ok_sup_rep.diagnostics);

        let bad_sup = parse(r#"
interface Base { pure fn id(self) Int }
interface Sub: Base { pure fn tag(self) Int }
record Item { v Int }
impl Sub for Item { pure fn tag(self) Int { self.v } }
"#).unwrap();
        let bad_sup_rep = check_program(&bad_sup);
        assert!(
            !bad_sup_rep.ok && bad_sup_rep.diagnostics.iter().any(|d| d.code == "E0501"),
            "missing supertrait impl must trigger E0501: {:?}",
            bad_sup_rep.diagnostics
        );

        // 4. `From[T]` + `?` negative control (no `From` impl -> E0205) & `.into()` negative control
        let bad_try = parse(r#"
record E1 { x Int }
record E2 { y Int }
pure fn inner() Result[Int, E1] { Err(E1 { x = 1 }) }
pub pure fn outer() Result[Int, E2] {
    let v = inner()?
    Ok(v)
}
"#).unwrap();
        let bad_try_rep = check_program(&bad_try);
        assert!(
            !bad_try_rep.ok && bad_try_rep.diagnostics.iter().any(|d| d.code == "E0205"),
            "`?` without From impl must trigger E0205: {:?}",
            bad_try_rep.diagnostics
        );

        // 5. Nested in-place mutation immutability check (E0203)
        let bad_mut = parse(r#"
record Pt { x Int }
pub fn f() Int {
    let xs List[List[Int]] = [[1]]
    xs[0].push(2)
    xs[0][0] = 9
    let pts List[Pt] = [Pt { x = 1 }]
    pts[0].x = 5
    0
}
"#).unwrap();
        let bad_mut_rep = check_program(&bad_mut);
        assert!(
            !bad_mut_rep.ok && bad_mut_rep.diagnostics.iter().filter(|d| d.code == "E0203").count() >= 3,
            "immutable nested mutation must trigger >=3 E0203 diagnostics: {:?}",
            bad_mut_rep.diagnostics
        );

        // 6. `.len()` in `where`, `requires`, `ensures`, `invariant`, and `while i < xs.len()` bounds elision!
        let dot_len_ok = parse(r#"
pub record NonEmpty {
    items List[Int] where self.items.len() > 0
}

pub pure fn first_elem(xs List[Int]) Int
    requires xs.len() > 0
{
    xs[0]
}

pub pure fn sum_list(xs List[Int]) Int {
    var total = 0
    var i = 0
    while i < xs.len()
        invariant i >= 0 && i <= xs.len()
    {
        total += xs[i]
        i += 1
    }
    total
}

pub pure fn copy_same_len(xs List[Int]) List[Int]
    ensures result.len() == xs.len()
{
    var out List[Int] = []
    var i = 0
    while i < xs.len()
        invariant i >= 0 && i <= xs.len() && out.len() == i
    {
        out = push(out, xs[i])
        i += 1
    }
    out
}
"#).unwrap();
        let dot_len_rep = check_program(&dot_len_ok);
        assert!(
            dot_len_rep.ok,
            "OOP `.len()` in contracts & while-bounds must verify cleanly: {:?}",
            dot_len_rep.diagnostics
        );
        assert!(
            !dot_len_rep.proved_safe_indices.is_empty(),
            "expected bounds-check elision on `xs[0]` and `xs[i]` with `xs.len()`!"
        );

        let dot_len_bad = parse(r#"
pub pure fn wrong_dot_len(xs List[Int]) List[Int]
    ensures result.len() == xs.len() + 1
{
    var out List[Int] = []
    var i = 0
    while i < xs.len()
        invariant i >= 0 && i <= xs.len() && out.len() == i
    {
        out = push(out, xs[i])
        i += 1
    }
    out
}
"#).unwrap();
        let dot_len_bad_rep = check_program(&dot_len_bad);
        assert!(
            !dot_len_bad_rep.ok
                && dot_len_bad_rep.diagnostics.iter().any(|d| d.code == "V1004" || d.code == "V1005"),
            "false `result.len() == xs.len() + 1` postcondition MUST be rejected: {:?}",
            dot_len_bad_rep.diagnostics
        );
    }


    #[test]
    fn e1_interprocedural_pure_relational_branch_and_length_summaries_zero_annotations() {
        // Notice ZERO `ensures` annotations on `clamp_idx`, `abs_val`, `append_one`,
        // `add_two`, or `add_one` (and `add_two` is declared BEFORE `add_one`!).
        let src = r#"
pub pure fn clamp_idx(x Int, lo Int, hi Int) Int
    requires lo <= hi
{
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub pure fn abs_val(x Int) Int {
    if x < 0 { -x } else { x }
}

pub pure fn append_one(xs List[Int], v Int) List[Int] {
    push(xs, v)
}

pub pure fn add_two(x Int) Int {
    add_one(x) + 1
}

pub pure fn add_one(x Int) Int {
    x + 1
}

pub fn use_zero_annotation_summaries(xs List[Int], k Int, x Int) Int
    requires len(xs) > 0
    ensures result >= 0
{
    let idx = clamp_idx(k, 0, len(xs) - 1)
    let v = xs[idx]
    let ys = append_one(xs, v)
    let last = ys[len(xs)]
    let a = abs_val(last)
    let b = add_two(a)
    assert(b >= a + 2)
    b
}
"#;
        let prog = parse(src).expect("parse E1 zero-annotation summary program");
        let rep = check_program(&prog);
        assert!(
            rep.ok,
            "E1 zero-annotation interprocedural summaries failed: {:?}",
            rep.diagnostics
        );
        assert!(
            rep.proved_safe_indices.len() >= 2,
            "expected BOTH `xs[idx]` (via clamp_idx) and `ys[len(xs)]` (via append_one) bounds checks proved safe, got: {:?}",
            rep.proved_safe_indices
        );
    }


    #[test]
    fn f1_scoped_assert_by_opaque_and_reveal_positive_and_negative() {
        // Positive: `@verify.opaque` hides body by default, `assert ... by { reveal(...) }`
        // proves the fact inside the isolated scope and exports ONLY the proved assertion.
        let ok_src = r#"
import std.verify

@verify.opaque
pub pure fn fee_formula(amt Int) Int {
    amt * 3 + 7
}

pub fn test_reveal_scoped() Int
    ensures result == 37
{
    assert fee_formula(10) == 37 by {
        reveal(fee_formula)
    }
    fee_formula(10)
}
"#;
        let prog_ok = parse(ok_src).unwrap();
        let rep_ok = check_program(&prog_ok);
        assert!(
            rep_ok.ok,
            "F1 positive `assert ... by {{ reveal(...) }}` failed: {:?}",
            rep_ok.diagnostics
        );

        // Negative 1: without `reveal`, `@verify.opaque` body stays hidden -> MUST fail closed!
        let hidden_src = r#"
import std.verify

@verify.opaque
pub pure fn fee_formula(amt Int) Int {
    amt * 3 + 7
}

pub ghost fn test_opaque_stays_hidden() {
    assert fee_formula(10) == 37
}
"#;
        let prog_hidden = parse(hidden_src).unwrap();
        let rep_hidden = check_program(&prog_hidden);
        assert!(
            !rep_hidden.ok && rep_hidden.diagnostics.iter().any(|d| d.code == "E0434"),
            "F1 negative: unrevealed `@verify.opaque` body MUST NOT leak to Z3: {:?}",
            rep_hidden.diagnostics
        );

        // Negative 2: `reveal(fee_formula)` inside `assert ... by { ... }` MUST NOT leak out
        // into subsequent assertions after the `by` block closes!
        let scope_leak_src = r#"
import std.verify

@verify.opaque
pub pure fn fee_formula(amt Int) Int {
    amt * 3 + 7
}

pub ghost fn test_reveal_does_not_leak() {
    assert fee_formula(10) == 37 by {
        reveal(fee_formula)
    }
    assert fee_formula(20) == 67
}
"#;
        let prog_leak = parse(scope_leak_src).unwrap();
        let rep_leak = check_program(&prog_leak);
        assert!(
            !rep_leak.ok && rep_leak.diagnostics.iter().any(|d| d.code == "E0434"),
            "F1 negative: `reveal` inside `assert ... by` MUST stay scoped and not leak: {:?}",
            rep_leak.diagnostics
        );
    }


    #[test]
    fn f2_ghost_mathematical_views_seq_map_set_multiset_smt_and_non_interference() {
        let ok_src = r#"
pub record LedgerState {
    total Int
    ghost balances GhostMap[Int, Int]
    ghost history GhostSeq[Int]
    ghost seen GhostSet[Int]
    ghost counts GhostMultiset[Int]
}

pub fn credit(inout st LedgerState, acct Int, amt Int)
    requires amt > 0
    ensures st.total == old(st.total) + amt
    ensures st.balances.get(acct) == old(st.balances).get(acct) + amt
    ensures st.seen.contains(acct)
    ensures st.counts.count(acct) == old(st.counts).count(acct) + 1
    ensures st.history.len() == old(st.history).len() + 1
{
    st.total = st.total + amt
    ghost {
        let cur = st.balances.get(acct)
        st.balances = st.balances.insert(acct, cur + amt)
        st.history = st.history.push(amt)
        st.seen = st.seen.insert(acct)
        st.counts = st.counts.insert(acct)
    }
}

pub ghost fn verify_ghost_views_algebra() {
    let m0 = GhostMap[Int, Int].empty()
    let m1 = m0.insert(101, 50)
    let m2 = m1.insert(202, 80)
    assert m2.get(101) == 50
    assert m2.get(202) == 80
    assert m2.get(999) == 0

    let s0 = GhostSeq[Int].empty()
    let s1 = s0.push(10).push(20)
    assert s1.len() == 2
    assert s1.get(0) == 10
    assert s1.get(1) == 20

    let a = GhostSet[Int].empty().insert(7)
    let b = a.union(GhostSet[Int].empty().insert(9))
    assert b.contains(7) && b.contains(9)
    assert a.subset(b)

    let ms = GhostMultiset[Int].empty().insert(5).insert(5).remove(5)
    assert ms.count(5) == 1
}
"#;
        let prog_ok = parse(ok_src).unwrap();
        let rep_ok = check_program(&prog_ok);
        assert!(
            rep_ok.ok,
            "F2 ghost mathematical views SMT verification failed: {:?}",
            rep_ok.diagnostics
        );

        // Negative 1: false GhostMap assertion rejected fail-closed
        let bad_val = parse(r#"
pub ghost fn bad_map_assertion() {
    let m = GhostMap[Int, Int].empty().insert(1, 42)
    assert m.get(1) == 99
}
"#).unwrap();
        let rep_bad = check_program(&bad_val);
        assert!(
            !rep_bad.ok && rep_bad.diagnostics.iter().any(|d| d.code == "E0434"),
            "F2 negative: false GhostMap assertion MUST fail: {:?}",
            rep_bad.diagnostics
        );

        // Negative 2: leaking GhostMap value into production return triggers E0703 non-interference!
        let leak_src = parse(r#"
pub record BoxM {
    ghost m GhostMap[Int, Int]
    x Int
}

pub fn leak_ghost_map(b BoxM) Int {
    b.m.get(1)
}
"#).unwrap();
        let rep_leak = check_program(&leak_src);
        assert!(
            !rep_leak.ok && rep_leak.diagnostics.iter().any(|d| d.code == "E0703"),
            "F2 negative: leaking GhostMap into production return MUST emit E0703: {:?}",
            rep_leak.diagnostics
        );
    }


    #[test]
    fn f3_unbounded_typed_quantifiers_and_triggers_positive_and_negative() {
        let ok_src = r#"
pub pure fn double_it(x Int) Int {
    x + x
}

pub ghost fn test_unbounded_quantifiers_with_triggers(k Int) {
    assert forall x Int @verify.trigger(double_it(x)) { double_it(x) == 2 * x }
    assert exists y Int { y > k && y < k + 2 }
}
"#;
        let prog_ok = parse(ok_src).unwrap();
        let rep_ok = check_program(&prog_ok);
        assert!(
            rep_ok.ok,
            "F3 unbounded typed quantifiers + @verify.trigger failed: {:?}",
            rep_ok.diagnostics
        );

        // Negative: false unbounded universal quantifier rejected fail-closed
        let bad_src = parse(r#"
pub ghost fn bad_unbounded_forall() {
    assert forall x Int { x + 1 > 2 * x }
}
"#).unwrap();
        let rep_bad = check_program(&bad_src);
        assert!(
            !rep_bad.ok && rep_bad.diagnostics.iter().any(|d| d.code == "E0434"),
            "F3 negative: false unbounded forall MUST fail: {:?}",
            rep_bad.diagnostics
        );
    }


    #[test]
    fn f4_ghost_linear_records_single_consumption_and_zero_drop() {
        let ok_src = r#"
pub ghost linear record ReservationToken {
    sku Int
    qty Int
}

impl ReservationToken {
    pub fn consume(self) {}
}

pub fn valid_linear_flow(sku Int, qty Int) Int {
    let tok = ReservationToken { sku = sku, qty = qty }
    tok.consume()
    qty
}
"#;
        let prog_ok = parse(ok_src).unwrap();
        let rep_ok = check_program(&prog_ok);
        assert!(
            rep_ok.ok,
            "F4 valid ghost linear record flow failed: {:?}",
            rep_ok.diagnostics
        );

        // Negative 1: silent drop of `ghost linear` token -> E0821
        let drop_src = parse(r#"
pub ghost linear record ReservationToken {
    sku Int
    qty Int
}

pub fn dropped_token(sku Int, qty Int) Int {
    let tok = ReservationToken { sku = sku, qty = qty }
    qty
}
"#).unwrap();
        let rep_drop = check_program(&drop_src);
        assert!(
            !rep_drop.ok && rep_drop.diagnostics.iter().any(|d| d.code == "E0821"),
            "F4 negative: dropped ghost linear token MUST emit E0821: {:?}",
            rep_drop.diagnostics
        );

        // Negative 2: double consumption of `ghost linear` token -> E0821
        let double_src = parse(r#"
pub ghost linear record ReservationToken {
    sku Int
    qty Int
}

impl ReservationToken {
    pub fn consume(self) {}
}

pub fn double_consumed_token(sku Int, qty Int) {
    let tok = ReservationToken { sku = sku, qty = qty }
    tok.consume()
    tok.consume()
}
"#).unwrap();
        let rep_double = check_program(&double_src);
        assert!(
            !rep_double.ok && rep_double.diagnostics.iter().any(|d| d.code == "E0821"),
            "F4 negative: double-consumed ghost linear token MUST emit E0821: {:?}",
            rep_double.diagnostics
        );
    }
