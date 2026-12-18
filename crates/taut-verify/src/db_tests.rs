    use super::*;

    #[test]
    fn reactive_view_bounds_change_invalidates_disk_and_memory_cache() {
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let load_src = |src: &str, name: &str| {
            let fake = repo_root.join(format!("examples/dast_mini/__{}.taut", name));
            let mut ov = BTreeMap::new();
            ov.insert(fake.clone(), src.to_string());
            taut_pkg::load_package_with_overlays(
                &fake,
                taut_pkg::LoadMode::Production,
                &BTreeMap::new(),
                &ov,
            )
            .unwrap()
        };
        let ok_src = r#"
import std.sync as sync

@sync.view(
    "session.msg_list",
    durability = "Reconstructible",
    max_items = 50,
    max_payload = 16 MiB,
    max_frame = 4 MiB,
    journal_budget = 16 MiB,
    offline_recovery = "BoundedReset"
)
pub record SyncView {
    session_id Text
}
"#;
        let bad_src = ok_src.replace("BoundedReset", "NeverReset");
        let ok_prog = load_src(ok_src, "db_cache_ok");
        let bad_prog = load_src(&bad_src, "db_cache_bad");
        assert_ne!(
            program_full_hash(&ok_prog),
            program_full_hash(&bad_prog),
            "@sync.view declaration edits must change program_full_hash"
        );

        let cache_dir = std::env::temp_dir().join(format!(
            "taut_verify_cache_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&cache_dir);
        let (r1, hit1) = check_program_cached_on_disk(&ok_prog, &cache_dir);
        assert!(r1.ok && !hit1, "first BoundedReset check should pass with miss");
        let (r2, hit2) = check_program_cached_on_disk(&ok_prog, &cache_dir);
        assert!(r2.ok && hit2, "second BoundedReset check should hit cache");
        let (r3, hit3) = check_program_cached_on_disk(&bad_prog, &cache_dir);
        let _ = std::fs::remove_dir_all(&cache_dir);
        assert!(!hit3, "NeverReset must NEVER hit BoundedReset cache entry");
        assert!(
            !r3.ok && r3.diagnostics.iter().any(|d| d.code == "P2014"),
            "NeverReset with bounded journal_budget must fail with P2014, got: {:?}",
            r3.diagnostics
        );
    }

    #[test]
    fn extern_fn_is_variadic_change_invalidates_disk_and_memory_cache() {
        let var_src = r#"
extern "C" {
    fn mysum(a Int, ...) Int
}
pub fn main() Int {
    unsafe { mysum(1, 2) }
}
"#;
        let nonvar_src = var_src.replace(", ...", "     ");
        let var_prog = parse(var_src).unwrap();
        let nonvar_prog = parse(&nonvar_src).unwrap();
        assert_ne!(
            program_signature_hash(&var_prog),
            program_signature_hash(&nonvar_prog),
            "ExternFn.is_variadic change must invalidate program_signature_hash"
        );
        assert_ne!(
            program_full_hash(&var_prog),
            program_full_hash(&nonvar_prog),
            "ExternFn.is_variadic change must invalidate program_full_hash"
        );

        let cache_dir = std::env::temp_dir().join(format!(
            "taut_verify_variadic_cache_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&cache_dir);
        let (r1, hit1) = check_program_cached_on_disk(&var_prog, &cache_dir);
        assert!(r1.ok && !hit1, "variadic extern call should pass with miss");
        let (r2, hit2) = check_program_cached_on_disk(&nonvar_prog, &cache_dir);
        let _ = std::fs::remove_dir_all(&cache_dir);
        assert!(!hit2, "removing `, ...` must NEVER hit variadic cache entry");
        assert!(
            !r2.ok && r2.diagnostics.iter().any(|d| d.code == "E0202"),
            "non-variadic call with extra arg must fail with E0202, got: {:?}",
            r2.diagnostics
        );
    }

    #[test]
    fn stale_v3_disk_cache_is_invalidated_by_v4_verifier() {
        let src = r#"
pub pure fn inc(x Float) Float { x + 1.0 }
pub fn check_inc(x Float) Float
    ensures result > x
{
    inc(x)
}
"#;
        let prog = parse(src).unwrap();
        let cache_dir = std::env::temp_dir().join(format!(
            "taut_verify_v4_cache_invalidation_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&cache_dir);
        std::fs::create_dir_all(&cache_dir).unwrap();
        // Seed a legacy `verify_v3.json` entry claiming PASS (as produced by b689745).
        let fake_pass = check_program(&parse("pub fn ok() Int { 1 }").unwrap());
        assert!(fake_pass.ok);
        let mut stale_map = BTreeMap::new();
        stale_map.insert(format!("v3_{}", program_full_hash(&prog)), fake_pass);
        std::fs::write(
            cache_dir.join("verify_v3.json"),
            serde_json::to_string(&stale_map).unwrap(),
        )
        .unwrap();

        let (report, hit) = check_program_cached_on_disk(&prog, &cache_dir);
        let _ = std::fs::remove_dir_all(&cache_dir);
        assert!(!hit, "v4 verifier must NEVER hit stale verify_v3.json cache");
        assert!(
            !report.ok && report.diagnostics.iter().any(|d| d.code == "V1004"),
            "unbounded float inc(x) > x must fail with V1004, got: {:?}",
            report.diagnostics
        );
    }

    #[test]
    fn stale_verify_cache_versions_are_pruned_on_persist() {
        let prog = parse("pub pure fn ok(x Int) Int ensures result == x { x }").unwrap();
        let cache_dir = std::env::temp_dir().join(format!(
            "taut_verify_prune_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&cache_dir);
        std::fs::create_dir_all(&cache_dir).unwrap();
        let old1 = cache_dir.join("verify_v1.json");
        let old14 = cache_dir.join("verify_v14.json");
        std::fs::write(&old1, "{}").unwrap();
        std::fs::write(&old14, "{}").unwrap();

        let (rep, hit) = check_program_cached_on_disk(&prog, &cache_dir);
        assert!(rep.ok && !hit);
        assert!(!old1.exists(), "stale verify_v1.json must be pruned");
        assert!(!old14.exists(), "stale verify_v14.json must be pruned");
        assert!(cache_dir.join(format!("verify_{}", VERIFY_CACHE_VERSION)).is_dir());
        let _ = std::fs::remove_dir_all(&cache_dir);
    }

    #[test]
    fn modelcheck_disk_cache_hits_on_unchanged_and_invalidates_on_edit() {
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let load_inline = |name: &str, src: &str| {
            let fake = repo_root.join(format!("examples/protocols/__{}.taut", name));
            let mut ov = BTreeMap::new();
            ov.insert(fake.clone(), src.to_string());
            taut_pkg::load_package_with_overlays(
                &fake,
                taut_pkg::LoadMode::Production,
                &BTreeMap::new(),
                &ov,
            )
            .expect("load mc fixture")
        };
        let src_ok = r#"
import std.verify

pub record Counter {
    val Int
}

pub enum Ev { Inc }
pub enum Rej { Maxed }

@verify.model_check(name = "ok_case", init = init_c, events = evs_c, invariants = [bounded], max_states = 16)
impl StateMachine for Counter {
    type Event = Ev
    type Rejection = Rej
    pub pure fn step(self, ev Ev) Result[Counter, Rej] {
        match ev {
            Inc => if self.val < 3 {
                Ok(Counter { val = self.val + 1 })
            } else {
                Err(Maxed)
            }
        }
    }
}

pub pure fn init_c() Counter { Counter { val = 0 } }
pub pure fn evs_c(s Counter) List[Ev] { [Inc] }
pub pure fn bounded(s Counter) Bool { s.val <= 3 }
"#;
        let src_bad = src_ok.replace("s.val <= 3", "s.val <= 2");
        let prog_ok = load_inline("mc_cache_ok", src_ok);
        let prog_bad = load_inline("mc_cache_bad", &src_bad);
        let cache_dir = std::env::temp_dir().join(format!(
            "taut_mc_cache_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&cache_dir);
        let (r1, hit1) = check_program_protocols_cached_on_disk(&prog_ok, &cache_dir);
        assert!(
            r1.ok && !hit1 && !r1.cases.is_empty(),
            "first modelcheck should miss and pass: ok={} hit={} cases={:?}",
            r1.ok,
            hit1,
            r1.cases
        );
        let (r2, hit2) = check_program_protocols_cached_on_disk(&prog_ok, &cache_dir);
        assert!(
            r2.ok && hit2 && r2.cases.len() == r1.cases.len(),
            "unchanged modelcheck should hit disk cache: ok={} hit={} cases={:?}",
            r2.ok,
            hit2,
            r2.cases
        );
        let (r3, hit3) = check_program_protocols_cached_on_disk(&prog_bad, &cache_dir);
        let _ = std::fs::remove_dir_all(&cache_dir);
        assert!(
            !hit3 && !r3.ok,
            "edited invariant must invalidate modelcheck cache and fail: ok={} hit={} cases={:?}",
            r3.ok,
            hit3,
            r3.cases
        );
    }

    #[test]
    fn per_fn_ssa_counter_reset_keeps_downstream_vc_hashes_stable() {
        // Editing `alpha()` (adding extra branches/SSA vars) MUST NOT shift `ssa_counter`
        // inside `beta()`, so `beta()`'s L1 Z3 VCs remain 100% cache-identical!
        let v1 = r#"
pub pure fn alpha(x Int where self >= 0) Int {
    var a = x
    if a > 10 { a = a - 1 }
    a
}
pub pure fn beta(n Int where self >= 1 && self <= 32) Int {
    var s = 0
    var i = 0
    while i < n
        invariant 0 <= i && i <= n
        invariant 2 * s == i * (i - 1)
        decreases n - i
    {
        if i > 0 { s = s + i }
        i += 1
    }
    s
}
"#;
        let v2 = v1.replace(
            "if a > 10 { a = a - 1 }",
            "if a > 10 { a = a - 1 }\n    if a > 5 { a = a - 1 }\n    if a > 2 { a = a - 1 }",
        );
        let p1 = parse(v1).unwrap();
        let p2 = parse(&v2).unwrap();
        crate::smt::begin_proof_recording();
        let r1 = check_program(&p1);
        let c1 = crate::smt::end_proof_recording();
        assert!(r1.ok && !c1.is_empty());

        crate::smt::begin_proof_recording();
        let r2 = check_program(&p2);
        let c2 = crate::smt::end_proof_recording();
        assert!(r2.ok && !c2.is_empty());

        // Every proof certificate emitted for `beta` in v1 must have an IDENTICAL SHA-256 in v2!
        let h2: std::collections::BTreeSet<String> = c2.iter().map(|c| c.sha256.clone()).collect();
        let beta_certs_v1: Vec<&crate::smt::ExportedProofCert> = c1
            .iter()
            .filter(|c| {
                c.smtlib2.contains("(declare-const s Int)")
                    || c.smtlib2.contains("(declare-const n Int)")
            })
            .collect();
        assert!(
            !beta_certs_v1.is_empty(),
            "expected at least one L1 proof cert for `beta`"
        );
        for cert in beta_certs_v1 {
            assert!(
                h2.contains(&cert.sha256),
                "editing `alpha()` shifted `beta()` VC hash! cert:\n{}",
                cert.smtlib2
            );
        }
    }

    #[test]
    fn per_fn_early_cutoff_cache_skips_unchanged_fns_and_invalidates_on_sig_or_pure_edit() {
        let base_src = r#"
pub pure fn helper_leaf(x Int where self >= 0 && self <= 100) Int
    ensures result >= 0 && result <= 200
{
    x * 2
}

pub pure fn helper_scale(x Int where self >= 0 && self <= 100) Int
    ensures result >= 0 && result <= 200
{
    helper_leaf(x)
}

pub pure fn helper_other(x Int where self >= 0 && self <= 100) Int
    ensures result >= 0 && result <= 100
{
    x
}

pub fn worker_b(n Int where self >= 1 && self <= 10) Int
    ensures result >= 2
{
    var acc = 0
    var i = 0
    while i < n
        invariant 0 <= i && i <= n
        invariant acc >= 0
        decreases n - i
    {
        acc = acc + helper_other(1)
        i += 1
    }
    acc + 2
}

pub fn worker_a(n Int where self >= 1 && self <= 10) Int
    ensures result >= 2
{
    helper_scale(n)
}
"#;
        // 1. Editing `worker_a`'s non-pure body preserves `base_env_hash` AND unchanged `worker_b`'s key!
        let edited_body_src = base_src.replace("helper_scale(n)", "helper_scale(n) + 1");
        // 2. Editing `worker_a`'s signature (`ensures`) invalidates `base_env_hash`!
        let edited_sig_src = base_src.replace(
            "ensures result >= 2\n{\n    helper_scale(n)",
            "ensures result >= 1\n{\n    helper_scale(n)",
        );
        // 3. Editing `pure fn helper_leaf`'s body (same byte length so `worker_b` spans don't shift!)
        //    preserves `base_env_hash` AND `worker_b`'s key (unrelated!) while invalidating
        //    transitive callers `helper_scale` and `worker_a`!
        let edited_pure_src = base_src.replace("x * 2", "x + x");

        let p_base = parse(base_src).unwrap();
        let p_body = parse(&edited_body_src).unwrap();
        let p_sig = parse(&edited_sig_src).unwrap();
        let p_pure = parse(&edited_pure_src).unwrap();

        let empty_fns = BTreeMap::new();
        let env_base = compute_fn_env_index(&p_base, &empty_fns);
        let env_body = compute_fn_env_index(&p_body, &empty_fns);
        let env_sig = compute_fn_env_index(&p_sig, &empty_fns);
        let env_pure = compute_fn_env_index(&p_pure, &empty_fns);

        assert_eq!(
            env_base.base_env_hash, env_body.base_env_hash,
            "editing a non-pure fn body must preserve base_env_hash for early cutoff"
        );
        assert_ne!(
            env_base.base_env_hash, env_sig.base_env_hash,
            "editing a function signature/contract must invalidate base_env_hash"
        );
        assert_eq!(
            env_base.base_env_hash, env_pure.base_env_hash,
            "fn_v2: editing a non-global-root pure fn body must preserve base_env_hash"
        );

        fn find_fn<'a>(p: &'a Program, name: &str) -> &'a Item {
            p.items
                .iter()
                .find(|it| matches!(it, Item::Fn(f) if f.name == name))
                .unwrap()
        }
        let key_b_base = compute_fn_item_key(&env_base, find_fn(&p_base, "worker_b"), &p_base);
        let key_b_body = compute_fn_item_key(&env_body, find_fn(&p_body, "worker_b"), &p_body);
        let key_b_pure = compute_fn_item_key(&env_pure, find_fn(&p_pure, "worker_b"), &p_pure);
        let key_a_base = compute_fn_item_key(&env_base, find_fn(&p_base, "worker_a"), &p_base);
        let key_a_body = compute_fn_item_key(&env_body, find_fn(&p_body, "worker_a"), &p_body);
        let key_a_pure = compute_fn_item_key(&env_pure, find_fn(&p_pure, "worker_a"), &p_pure);
        let key_hs_base = compute_fn_item_key(&env_base, find_fn(&p_base, "helper_scale"), &p_base);
        let key_hs_pure = compute_fn_item_key(&env_pure, find_fn(&p_pure, "helper_scale"), &p_pure);

        assert_eq!(key_b_base, key_b_body, "unchanged sibling fn must reuse exact item key");
        assert_eq!(
            key_b_base, key_b_pure,
            "fn_v2: editing unrelated pure fn `helper_leaf` must NOT invalidate `worker_b`"
        );
        assert_ne!(key_a_base, key_a_body, "edited fn must compute a fresh item key");
        assert_ne!(
            key_hs_base, key_hs_pure,
            "fn_v2: direct caller `helper_scale` of edited pure fn MUST be invalidated"
        );
        assert_ne!(
            key_a_base, key_a_pure,
            "fn_v2: transitive caller `worker_a` -> `helper_scale` -> `helper_leaf` MUST be invalidated"
        );

        // Run real check_program on both and verify correctness (plus warm lookup when cache enabled)
        let r_base = check_program(&p_base);
        let r_body = check_program(&p_body);
        let r_pure = check_program(&p_pure);
        assert!(r_base.ok, "base failed: {:?}", r_base.diagnostics);
        assert!(r_body.ok, "edited body failed: {:?}", r_body.diagnostics);
        assert!(r_pure.ok, "edited pure failed: {:?}", r_pure.diagnostics);
        if !fn_mem_cache_disabled() {
            assert!(
                load_fn_delta_cached(&key_b_body).is_some(),
                "unchanged `worker_b` delta should be present in per-fn cache after base check"
            );
            assert!(
                load_fn_delta_cached(&key_b_pure).is_some(),
                "unrelated `worker_b` delta should stay warm even after editing `pure fn helper_leaf`"
            );
        }
    }

    #[test]
    fn parallel_verify_matches_serial_verify_deterministically() {
        let src = r#"
pub record Vec2 { x Float, y Float }

pub pure fn clamp_idx(i Int where self >= 0 && self <= 50) Int {
    if i > 10 { 10 } else { i }
}

pub pure fn vec_dot(a Vec2, b Vec2) Float {
    a.x * b.x + a.y * b.y
}

pub pure fn vec_scale(a Vec2, s Float) Vec2 {
    Vec2 { x = a.x * s, y = a.y * s }
}

pub fn f1(n Int where self >= 1 && self <= 20) Int ensures result >= 0 {
    var s = 0
    var i = 0
    while i < n invariant 0 <= i && i <= n invariant s >= 0 decreases n - i {
        s = s + clamp_idx(i)
        i += 1
    }
    s
}

pub fn f2(n Int where self >= 1 && self <= 20) Int ensures result >= n {
    var s = 0
    var i = 0
    while i < n invariant 0 <= i && i <= n invariant s >= i decreases n - i {
        s = s + 1
        i += 1
    }
    s
}

pub fn f3(a Int where self >= 0 && self <= 10, b Int where self >= 1 && self <= 10) Int
    ensures result >= 0
{
    (a * 10) / b
}

pub fn f4(xs List[Int] where len(self) >= 2) Int {
    xs[0] + xs[1]
}

pub fn f5(v Vec2) Float {
    vec_dot(vec_scale(v, 2.0), v)
}

pub fn f6(x Int where self >= 5 && self <= 15) Int ensures result >= 0 {
    x - 5
}
"#;
        let prog = parse(src).unwrap();
        let serial = crate::checker::check_program_with_options(&prog, true, true);
        let parallel = crate::checker::check_program_with_options(&prog, false, true);
        assert!(serial.ok, "serial check failed: {:?}", serial.diagnostics);
        assert_eq!(serial.ok, parallel.ok);
        assert_eq!(serial.diagnostics.len(), parallel.diagnostics.len());
        assert_eq!(serial.proofs.len(), parallel.proofs.len());
        assert_eq!(serial.proved_safe_indices, parallel.proved_safe_indices);
        assert_eq!(serial.infallible_casts, parallel.infallible_casts);
        assert_eq!(
            format!("{:?}", serial.mir),
            format!("{:?}", parallel.mir),
            "parallel VerifiedMir must match serial deterministically"
        );
        // Verify deterministic proof ordering!
        let s_obs: Vec<&str> = serial.proofs.iter().map(|p| p.obligation.as_str()).collect();
        let p_obs: Vec<&str> = parallel.proofs.iter().map(|p| p.obligation.as_str()).collect();
        assert_eq!(s_obs, p_obs, "parallel verification proof order must match serial deterministically");
    }

    #[test]
    fn upstream_declaration_mutations_invalidate_downstream_fn_cache_matrix() {
        // Exhaustive upstream mutation invalidation matrix (`D-17`):
        // Mutating ANY upstream declaration (`const`, `type ... where`, `record ... where`,
        // `enum`, `interface`, `impl`, `extern fn`, `pure fn` body) MUST invalidate downstream
        // verification keys (via either `base_env_hash` or per-function `compute_fn_item_key`).
        let base_src = r#"
pub const BASE_CAP Int = 100
pub alias Bounded = Int where self >= 0 && self <= 50
pub record Boxed {
    lo Int
    hi Int
} where lo <= hi
pub enum Mode {
    Fast
    Safe(Int)
}
pub trait Scorer {
    pure fn score(self) Int ensures result >= 0
}
impl Scorer for Boxed {
    pub pure fn score(self) Int ensures result >= 0 {
        self.hi - self.lo
    }
}
extern "C" fn c_ext_probe(x Int) Int
pub pure fn pure_bias(x Int) Int {
    x + 1
}

pub fn consumer(b Boxed, m Mode, v Bounded) Int
    ensures result >= 0
{
    let s = b.score()
    let mv = match m {
        Mode.Fast => 1
        Mode.Safe(k) => if k >= 0 { k } else { 0 }
    }
    let pb = pure_bias(v)
    if pb >= 0 && s >= 0 && BASE_CAP > 0 { s + mv + pb } else { 0 }
}
"#;
        let mutations: Vec<(&str, String)> = vec![
            ("const_value", base_src.replace("BASE_CAP Int = 100", "BASE_CAP Int = 200")),
            ("type_alias_where", base_src.replace("self <= 50", "self <= 80")),
            ("record_where", base_src.replace("where lo <= hi", "where lo <= hi && lo >= 0")),
            ("enum_variant", base_src.replace("Safe(Int)", "Safe(Int)\n    Turbo")),
            ("interface_ensures", base_src.replace("pure fn score(self) Int ensures result >= 0", "pure fn score(self) Int ensures result >= 1")),
            ("impl_method_body", base_src.replace("self.hi - self.lo", "self.hi - self.lo + 1")),
            ("extern_fn_sig", base_src.replace("c_ext_probe(x Int) Int", "c_ext_probe(x Int, y Int) Int")),
            ("pure_fn_body", base_src.replace("x + 1", "x + 2")),
        ];

        let p_base = parse(base_src).expect("parse base");
        let empty = BTreeMap::new();
        let env_base = compute_fn_env_index(&p_base, &empty);
        let consumer_base = p_base
            .items
            .iter()
            .find(|it| matches!(it, Item::Fn(f) if f.name == "consumer"))
            .expect("consumer fn");
        let key_base = compute_fn_item_key(&env_base, consumer_base, &p_base);

        for (label, mutated_src) in mutations {
            let p_mut = parse(&mutated_src)
                .unwrap_or_else(|e| panic!("parse mutation `{}` failed: {}", label, e));
            let env_mut = compute_fn_env_index(&p_mut, &empty);
            let consumer_mut = p_mut
                .items
                .iter()
                .find(|it| matches!(it, Item::Fn(f) if f.name == "consumer"))
                .expect("consumer fn in mutated");
            let key_mut = compute_fn_item_key(&env_mut, consumer_mut, &p_mut);
            assert!(
                env_base.base_env_hash != env_mut.base_env_hash || key_base != key_mut,
                "CACHE SOUNDNESS FAILURE: upstream `{}` mutation failed to invalidate downstream `consumer` cache key!",
                label
            );
        }
    }

    #[test]
    fn kova_p1_std_fn_cache_hits_across_distinct_programs_with_different_file_ids() {
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let load_inline = |name: &str, src: &str| {
            let fake = repo_root.join(format!("examples/basics/__{}.taut", name));
            let mut ov = BTreeMap::new();
            ov.insert(fake.clone(), src.to_string());
            taut_pkg::load_package_with_overlays(
                &fake,
                taut_pkg::LoadMode::Production,
                &BTreeMap::new(),
                &ov,
            )
            .expect("load std cache fixture")
        };
        let src_a = r#"
import std.time

pub fn prog_a() Int {
    time.days_from_civil(2026, 1, 1)
}
"#;
        // Program B imports std.math BEFORE std.time so `std/time` receives a different numeric `file_id`
        // AND completely different user items!
        let src_b = r#"
import std.math
import std.time

pub pure fn extra_user_helper(x Int) Int { x + 7 }

pub fn prog_b(x Int) Int {
    let d = time.days_from_civil(2026, 1, 1)
    let m = math.gcd(extra_user_helper(x), 12)
    d + m
}
"#;
        let prog_a = load_inline("kova_std_cache_a", src_a);
        let prog_b = load_inline("kova_std_cache_b", src_b);

        // Sanity-check that `std/time` indeed received distinct file_ids in prog_a vs prog_b
        // and that its per-item key is identical across both programs!
        let env_a = compute_fn_env_index(&prog_a, &BTreeMap::new());
        let env_b = compute_fn_env_index(&prog_b, &BTreeMap::new());
        let time_item_a = prog_a
            .items
            .iter()
            .find(|it| {
                let Item::Fn(f) = it else { return false };
                prog_a
                    .source_files
                    .get(f.span.file_id as usize)
                    .and_then(|p| canonical_std_rel_path(p))
                    .is_some_and(|r| r.starts_with("std/time/"))
            })
            .expect("std/time fn item in prog_a");
        let (time_fn_name, time_fid_a) = match time_item_a {
            Item::Fn(f) => (f.name.clone(), f.span.file_id),
            _ => unreachable!(),
        };
        let time_item_b = prog_b
            .items
            .iter()
            .find(|it| matches!(it, Item::Fn(f) if f.name == time_fn_name))
            .expect("matching std/time fn item in prog_b");
        let time_fid_b = match time_item_b {
            Item::Fn(f) => f.span.file_id,
            _ => unreachable!(),
        };
        assert_ne!(
            time_fid_a,
            time_fid_b,
            "fixture must assign distinct file_id to std/time across programs A and B"
        );
        let key_a = compute_fn_item_key(&env_a, time_item_a, &prog_a);
        let key_b = compute_fn_item_key(&env_b, time_item_b, &prog_b);
        assert!(
            key_a.starts_with("std_"),
            "std/ item key must use cross-program std_ namespace, got: {}",
            key_a
        );
        assert_eq!(
            key_a, key_b,
            "std/time item cache key MUST be identical across distinct programs with different file_ids!"
        );

        // Verify full check_program produces valid file_ids on all proofs for prog_b!
        let rep_a = check_program(&prog_a);
        assert!(rep_a.ok, "prog_a check failed: {:?}", rep_a.diagnostics);
        let rep_b = check_program(&prog_b);
        assert!(rep_b.ok, "prog_b check failed: {:?}", rep_b.diagnostics);
        assert!(
            rep_b.proofs.iter().all(|p| (p.span.file_id as usize) < prog_b.source_files.len()),
            "every proof span.file_id must remain valid after cross-program std/ cache re-anchoring"
        );
        let has_reanchored_time_proof = rep_b.proofs.iter().any(|p| p.span.file_id == time_fid_b);
        assert!(
            has_reanchored_time_proof,
            "expected std/time proofs in prog_b to be re-anchored to prog_b's file_id {}",
            time_fid_b
        );
    }

    #[test]
    fn checkfree_overflow_isolates_per_fn_cache_fail_closed() {
        let src_default = r#"
import std.verify

pub pure fn midpoint_ov(lo Int, hi Int) Int
    requires 0 <= lo && lo <= hi
    ensures result >= lo && result <= hi
{
    (lo + hi) / 2
}
"#;
        let prog_default = taut_syntax::parse(src_default).expect("parse midpoint_ov");
        let rep_default = check_program(&prog_default);
        assert!(rep_default.ok, "default mode allows runtime checked trap");
        // Adding `@verify.checkfree` MUST NOT reuse the non-checkfree per-fn cache entry!
        let src_cf = src_default.replace("pub pure fn", "@verify.checkfree\npub pure fn");
        let prog_cf = taut_syntax::parse(&src_cf).expect("parse midpoint_ov checkfree");
        let rep_cf = check_program(&prog_cf);
        assert!(
            !rep_cf.ok
                && rep_cf.diagnostics.iter().any(|d| d.code == "E0622"),
            "@verify.checkfree check MUST fail closed with E0622 on unproved overflow, got: {:?}",
            rep_cf.diagnostics
        );
    }

    #[test]
    fn checkfree_record_field_bounds_and_len_upper_bound() {
        let src_ok = r#"
import std.verify

pub record Window[T] {
    owner List[T]
    start Int
    count Int
    where start >= 0 && count >= 0 && start + count <= len(owner)
}

impl[T] Window[T] {
    @verify.checkfree
    pub pure fn get(self, idx Int) T
        requires idx >= 0 && idx < self.count
    {
        self.owner[self.start + idx]
    }
}
"#;
        let prog_ok = taut_syntax::parse(src_ok).expect("parse Window");
        let rep_ok = check_program(&prog_ok);
        assert!(
            rep_ok.ok,
            "record-field invariant + len() <= i64::MAX must prove `self.start + idx` overflow-free, got: {:?}",
            rep_ok.diagnostics
        );

        let src_bad = r#"
import std.verify

@verify.checkfree
pub pure fn len_plus_one(xs List[Int]) Int {
    len(xs) + 1
}
"#;
        let prog_bad = taut_syntax::parse(src_bad).expect("parse len_plus_one");
        let rep_bad = check_program(&prog_bad);
        assert!(
            !rep_bad.ok && rep_bad.diagnostics.iter().any(|d| d.code == "E0622"),
            "len(xs) + 1 MUST fail closed with E0622 under @verify.checkfree, got: {:?}",
            rep_bad.diagnostics
        );
    }

    #[test]
    fn virtual_std_math_bigint_single_file_verifies_cleanly() {
        let src = r#"
import std.math.bigint

pub pure fn demo(a Int, b Int) Text {
    let x = BigInt.from(a)
    let y = BigInt.from(b)
    let prod = (x + BigInt.one()) * y
    let rem = if y.is_zero() { BigInt.zero() } else { prod % y }
    rem.to_text()
}
"#;
        let prog = taut_syntax::parse(src).expect("parse virtual std.math.bigint");
        let rep = check_program(&prog);
        assert!(
            rep.ok,
            "virtual_std std.math.bigint + Rem (%) must verify cleanly, got: {:?}",
            rep.diagnostics
        );
    }

    #[test]
    fn phase1_cached_inferred_ensures_and_user_pkg_cone_isolation() {
        // 1. Phase-1 pure summary inference (`clamp_idx` without explicit `ensures`) must
        //    persist its inferred interval/ensures across warm `fn_v24` cache hits so downstream
        //    callers still elide bounds checks on a 1-line edit elsewhere!
        let base_src = r#"
pure fn clamp_idx(x Int) Int {
    if x < 0 { 0 } else if x > 2 { 2 } else { x }
}

pub fn pick(xs List[Int], idx Int) Int
    requires len(xs) == 3
{
    xs[clamp_idx(idx)]
}

pub fn unrelated(a Int) Int {
    a + 1
}
"#;
        let edited_src = base_src.replace("a + 1", "a + 2");
        let p1 = taut_syntax::parse(base_src).expect("parse base");
        let p2 = taut_syntax::parse(&edited_src).expect("parse edited");
        let r1 = check_program(&p1);
        assert!(r1.ok, "base check failed: {:?}", r1.diagnostics);
        assert!(
            !r1.mir.proved_safe_indices.is_empty(),
            "expected Phase-1 inferred summary on clamp_idx to prove xs[clamp_idx(idx)] in bounds"
        );
        let r2 = check_program(&p2);
        assert!(r2.ok, "edited check failed: {:?}", r2.diagnostics);
        assert_eq!(
            r1.mir.proved_safe_indices.len(),
            r2.mir.proved_safe_indices.len(),
            "cached Phase-1 inferred_ensures must preserve exact bounds-check elision on warm hit"
        );

        // 2. Multi-package user signature cone isolation: adding a new private helper to
        //    downstream `main.taut` MUST NOT invalidate upstream library `libpkg/math.taut`!
        let ws = std::env::temp_dir().join(format!(
            "taut_pkg_cone_iso_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&ws);
        let lib_dir = ws.join("libpkg");
        std::fs::create_dir_all(&lib_dir).unwrap();
        std::fs::write(
            ws.join("taut.toml"),
            "[package]\nname = \"cone_iso\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        std::fs::write(
            lib_dir.join("math.taut"),
            "pub pure fn add_one(x Int) Int requires x >= 0 && x <= 100 ensures result == x + 1 { x + 1 }\n",
        )
        .unwrap();
        let main_a = "import libpkg\npub fn main() Int { libpkg.add_one(5) }\n";
        let main_b = "import libpkg\npure fn extra_leaf_helper(z Int) Int { z + 9 }\npub fn main() Int { libpkg.add_one(5) }\n";
        std::fs::write(ws.join("main.taut"), main_a).unwrap();
        let prog_a = taut_pkg::load_package_with_overlays(
            &ws.join("main.taut"),
            taut_pkg::LoadMode::Production,
            &BTreeMap::new(),
            &BTreeMap::new(),
        )
        .expect("load prog_a");
        std::fs::write(ws.join("main.taut"), main_b).unwrap();
        let prog_b = taut_pkg::load_package_with_overlays(
            &ws.join("main.taut"),
            taut_pkg::LoadMode::Production,
            &BTreeMap::new(),
            &BTreeMap::new(),
        )
        .expect("load prog_b");

        let env_a = compute_fn_env_index(&prog_a, &BTreeMap::new());
        let env_b = compute_fn_env_index(&prog_b, &BTreeMap::new());
        let lib_a = prog_a
            .items
            .iter()
            .find(|it| matches!(it, Item::Fn(f) if f.name.ends_with("add_one")))
            .expect("lib add_one in prog_a");
        let lib_b = prog_b
            .items
            .iter()
            .find(|it| matches!(it, Item::Fn(f) if f.name.ends_with("add_one")))
            .expect("lib add_one in prog_b");
        assert_eq!(
            compute_fn_item_key(&env_a, lib_a, &prog_a),
            compute_fn_item_key(&env_b, lib_b, &prog_b),
            "adding a helper to downstream main.taut must NOT invalidate upstream libpkg item key"
        );
        // Editing upstream libpkg signature MUST invalidate downstream `main` item key!
        std::fs::write(
            lib_dir.join("math.taut"),
            "pub pure fn add_one(x Int) Int requires x >= 0 && x <= 100 ensures result == x + 2 { x + 2 }\n",
        )
        .unwrap();
        let prog_c = taut_pkg::load_package_with_overlays(
            &ws.join("main.taut"),
            taut_pkg::LoadMode::Production,
            &BTreeMap::new(),
            &BTreeMap::new(),
        )
        .expect("load prog_c");
        let env_c = compute_fn_env_index(&prog_c, &BTreeMap::new());
        let main_fn_b = prog_b
            .items
            .iter()
            .find(|it| matches!(it, Item::Fn(f) if f.name == "main"))
            .expect("main in prog_b");
        let main_fn_c = prog_c
            .items
            .iter()
            .find(|it| matches!(it, Item::Fn(f) if f.name == "main"))
            .expect("main in prog_c");
        assert_ne!(
            compute_fn_item_key(&env_b, main_fn_b, &prog_b),
            compute_fn_item_key(&env_c, main_fn_c, &prog_c),
            "editing upstream libpkg signature MUST invalidate downstream main item key"
        );
        let _ = std::fs::remove_dir_all(&ws);
    }

    #[test]
    fn upstream_private_body_edit_hits_downstream_cache_while_pub_contract_and_pure_invalidate() {
        let ws = std::env::temp_dir().join(format!(
            "taut_pkg_pub_digest_iso_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&ws);
        let up_dir = ws.join("upstream");
        let app_dir = ws.join("app");
        std::fs::create_dir_all(&up_dir).unwrap();
        std::fs::create_dir_all(&app_dir).unwrap();
        std::fs::write(
            ws.join("taut.toml"),
            "[package]\nname = \"pub_digest_iso\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();

        let up_v1 = r#"
fn priv_helper(x Int) Int {
    x + 1
}

pub fn safe_step(x Int) Int
    requires x >= 0
    ensures result >= 1
{
    let v = priv_helper(x)
    if v >= 1 { v } else { 1 }
}

pub pure fn scale2(x Int) Int
    requires x >= 0 && x <= 100
{
    x * 2
}
"#;
        let app_src = r#"
import upstream

pub fn consumer_a(n Int) Int
    requires n >= 0
    ensures result >= 1
{
    upstream.safe_step(n)
}

pub fn consumer_b(n Int) Int
    requires n >= 0 && n <= 10
    ensures result == n * 2
{
    upstream.scale2(n)
}
"#;
        std::fs::write(up_dir.join("lib.taut"), up_v1).unwrap();
        std::fs::write(app_dir.join("main.taut"), app_src).unwrap();

        let load = || {
            taut_pkg::load_package_with_overlays(
                &app_dir.join("main.taut"),
                taut_pkg::LoadMode::Production,
                &BTreeMap::new(),
                &BTreeMap::new(),
            )
            .expect("load workspace")
        };

        // Baseline check warms the per-function verification cache (even when CI sets
        // `TAUT_NO_CACHE=1` / `TAUT_NO_DISK_CACHE=1`).
        struct CacheEnvGuard {
            no_cache: Option<std::ffi::OsString>,
            no_disk: Option<std::ffi::OsString>,
            cache_dir: Option<std::ffi::OsString>,
        }
        impl Drop for CacheEnvGuard {
            fn drop(&mut self) {
                unsafe {
                    match &self.no_cache {
                        Some(v) => std::env::set_var("TAUT_NO_CACHE", v),
                        None => std::env::remove_var("TAUT_NO_CACHE"),
                    }
                    match &self.no_disk {
                        Some(v) => std::env::set_var("TAUT_NO_DISK_CACHE", v),
                        None => std::env::remove_var("TAUT_NO_DISK_CACHE"),
                    }
                    match &self.cache_dir {
                        Some(v) => std::env::set_var("TAUT_CACHE_DIR", v),
                        None => std::env::remove_var("TAUT_CACHE_DIR"),
                    }
                }
            }
        }
        let _cache_guard = CacheEnvGuard {
            no_cache: std::env::var_os("TAUT_NO_CACHE"),
            no_disk: std::env::var_os("TAUT_NO_DISK_CACHE"),
            cache_dir: std::env::var_os("TAUT_CACHE_DIR"),
        };
        unsafe {
            std::env::remove_var("TAUT_NO_CACHE");
            std::env::remove_var("TAUT_NO_DISK_CACHE");
            std::env::set_var("TAUT_CACHE_DIR", ws.join(".taut_cache"));
        }

        let p1 = load();
        let r1 = check_program(&p1);
        assert!(r1.ok, "v1 must verify cleanly: {:?}", r1.diagnostics);
        let env1 = compute_fn_env_index(&p1, &BTreeMap::new());
        let ca1 = p1.items.iter().find(|it| matches!(it, Item::Fn(f) if f.name == "consumer_a")).unwrap();
        let cb1 = p1.items.iter().find(|it| matches!(it, Item::Fn(f) if f.name == "consumer_b")).unwrap();
        let key_ca1 = compute_fn_item_key(&env1, ca1, &p1);
        let key_cb1 = compute_fn_item_key(&env1, cb1, &p1);

        // Edit 1: modify private helper body + add comments + add new private helper in upstream!
        let up_v2 = r#"
// Extra comment & whitespace
fn priv_helper(x Int) Int {
    let tmp = x + 7
    tmp + 3
}

fn extra_private_detail(z Int) Int {
    z * 5 + 1
}

pub fn safe_step(x Int) Int
    requires x >= 0
    ensures result >= 1
{
    let v = priv_helper(x)
    if v >= 1 { v } else { 1 }
}

pub pure fn scale2(x Int) Int
    requires x >= 0 && x <= 100
{
    x * 2
}
"#;
        std::fs::write(up_dir.join("lib.taut"), up_v2).unwrap();
        let p2 = load();
        let env2 = compute_fn_env_index(&p2, &BTreeMap::new());
        let ca2 = p2.items.iter().find(|it| matches!(it, Item::Fn(f) if f.name == "consumer_a")).unwrap();
        let cb2 = p2.items.iter().find(|it| matches!(it, Item::Fn(f) if f.name == "consumer_b")).unwrap();
        assert_eq!(
            key_ca1,
            compute_fn_item_key(&env2, ca2, &p2),
            "private upstream body/helper edit MUST preserve downstream consumer_a cache key"
        );
        assert_eq!(
            key_cb1,
            compute_fn_item_key(&env2, cb2, &p2),
            "private upstream body/helper edit MUST preserve downstream consumer_b cache key"
        );
        reset_fn_cache_stats();
        let r2 = check_program(&p2);
        let (hits2, misses2) = fn_cache_stats();
        assert!(r2.ok, "v2 must verify cleanly: {:?}", r2.diagnostics);
        assert!(
            hits2 >= 2,
            "expected downstream consumer_a & consumer_b to HIT cache on private upstream edit (hits={}, misses={})",
            hits2,
            misses2
        );

        // Edit 2: weaken `pub fn safe_step` ensures contract (`result >= 1` -> `result >= 0`)!
        let up_v3 = up_v1.replace("ensures result >= 1", "ensures result >= 0");
        std::fs::write(up_dir.join("lib.taut"), &up_v3).unwrap();
        let p3 = load();
        let env3 = compute_fn_env_index(&p3, &BTreeMap::new());
        let ca3 = p3.items.iter().find(|it| matches!(it, Item::Fn(f) if f.name == "consumer_a")).unwrap();
        assert_ne!(
            key_ca1,
            compute_fn_item_key(&env3, ca3, &p3),
            "editing pub upstream ensures contract MUST invalidate downstream consumer_a key"
        );
        let r3 = check_program(&p3);
        assert!(
            !r3.ok && r3.diagnostics.iter().any(|d| d.code == "V1004"),
            "weakened upstream ensures MUST fail closed downstream consumer_a, got: {:?}",
            r3.diagnostics
        );

        // Edit 3: modify unfolded `pub pure fn scale2` body (`x * 2` -> `x * 3`)!
        let up_v4 = up_v1.replace("x * 2", "x * 3");
        std::fs::write(up_dir.join("lib.taut"), &up_v4).unwrap();
        let p4 = load();
        let env4 = compute_fn_env_index(&p4, &BTreeMap::new());
        let cb4 = p4.items.iter().find(|it| matches!(it, Item::Fn(f) if f.name == "consumer_b")).unwrap();
        assert_ne!(
            key_cb1,
            compute_fn_item_key(&env4, cb4, &p4),
            "editing unfolded pub pure upstream body MUST invalidate downstream consumer_b key"
        );
        let r4 = check_program(&p4);
        assert!(
            !r4.ok && r4.diagnostics.iter().any(|d| d.code == "V1004"),
            "edited unfolded pub pure body MUST fail closed downstream consumer_b, got: {:?}",
            r4.diagnostics
        );

        let _ = std::fs::remove_dir_all(&ws);
    }

    #[test]
    fn wave4_cli_vs_lsp_semantic_isolation_and_multi_wave_streaming_parity() {
        // Generate > 136 functions so Phase 2 exercises multiple bounded streaming waves (> 128).
        let mut src = String::from(
            "pub pure fn base_step(x Int) Int requires x >= 0 && x <= 1000 ensures result == x + 1 { x + 1 }\n",
        );
        for i in 0..136 {
            src.push_str(&format!(
                "pub fn worker_{i}(arr List[Int], idx Int) Int requires len(arr) > 4 && idx >= 0 && idx < 4 ensures result >= 0 {{\n    let v = arr[idx]\n    let s = base_step({i})\n    if v >= 0 {{ v + s }} else {{ s }}\n}}\n",
                i = i
            ));
        }
        let mut prog = taut_syntax::parse(&src).expect("parse multi-wave program");
        taut_syntax::expand_program(&mut prog).expect("expand multi-wave program");

        // 1. CLI mode (`collect_semantic = false`, `retain_fn_mem_cache = false`)
        let cli_rep = crate::check_program_for_cli(&prog);
        assert!(cli_rep.ok, "cli check failed: {:?}", cli_rep.diagnostics);
        assert!(
            cli_rep.semantic.local_types.is_empty()
                && cli_rep.semantic.scopes.is_empty()
                && cli_rep.semantic.binding_defs.is_empty()
                && cli_rep.semantic.hir.index_ops.is_empty(),
            "CLI mode must skip LSP-only semantic index and duplicate semantic.hir clone"
        );
        assert!(
            !cli_rep.mir.hir.index_ops.is_empty(),
            "CLI mode MUST preserve full mir.hir for codegen backends"
        );
        // Every proved node in mir must remain mapped in the filtered mir.node_spans table.
        for key in cli_rep.mir.proved_safe_indices.iter() {
            assert!(
                cli_rep.mir.node_spans.contains_key(&key.node_id),
                "filtered node_spans missing proved_safe_indices node {:?}",
                key.node_id
            );
        }
        for key in cli_rep.mir.proved_no_overflow.iter() {
            assert!(
                cli_rep.mir.node_spans.contains_key(&key.node_id),
                "filtered node_spans missing proved_no_overflow node {:?}",
                key.node_id
            );
        }

        // 2. Full LSP mode (`collect_semantic = true`) right after CLI mode must NOT receive an
        //    empty cached semantic delta from CLI mode, AND must match proof counts 100%!
        let lsp_rep = check_program(&prog);
        assert!(lsp_rep.ok, "lsp check failed: {:?}", lsp_rep.diagnostics);
        assert_eq!(
            cli_rep.proofs.len(),
            lsp_rep.proofs.len(),
            "CLI streaming mode and full LSP mode must produce 100% identical proof counts"
        );
        assert_eq!(
            cli_rep.mir.proved_safe_indices, lsp_rep.mir.proved_safe_indices,
            "CLI and LSP modes must match proved_safe_indices 100%"
        );
        assert_eq!(
            cli_rep.mir.proved_no_overflow, lsp_rep.mir.proved_no_overflow,
            "CLI and LSP modes must match proved_no_overflow 100%"
        );
        assert_eq!(
            cli_rep.mir.hir.index_ops.len(),
            lsp_rep.mir.hir.index_ops.len(),
            "CLI and LSP modes must match mir.hir.index_ops 100%"
        );
        assert!(
            !lsp_rep.semantic.scopes.is_empty()
                && !lsp_rep.semantic.binding_defs.is_empty()
                && lsp_rep.semantic.hir.index_ops.len() == lsp_rep.mir.hir.index_ops.len(),
            "LSP mode must retain full semantic index and semantic.hir even after CLI mode cached"
        );

        // 3. Disk cache round-trip via streaming JSON (`BufWriter`/`BufReader`) preserves mir.hir & proofs.
        let cache_dir = std::env::temp_dir().join(format!(
            "taut_wave4_stream_cache_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&cache_dir);
        let (disk_miss, hit1) = check_program_cached_on_disk(&prog, &cache_dir);
        assert!(!hit1, "first disk check should be a miss");
        assert!(disk_miss.ok);
        let (disk_hit, hit2) = check_program_cached_on_disk(&prog, &cache_dir);
        assert!(hit2, "second disk check should be a hit");
        assert_eq!(disk_hit.proofs.len(), cli_rep.proofs.len());
        assert_eq!(
            disk_hit.mir.proved_safe_indices,
            cli_rep.mir.proved_safe_indices
        );
        assert_eq!(
            disk_hit.mir.hir.index_ops.len(),
            cli_rep.mir.hir.index_ops.len()
        );
        let _ = std::fs::remove_dir_all(&cache_dir);
    }

    #[test]
    fn wave6a_cli_summary_fast_cache_and_parallel_full_hash_determinism() {
        let mut src = String::from("pub record Boxed { v Int }\n");
        for i in 0..140 {
            src.push_str(&format!(
                "pub pure fn fn_{i}(xs List[Int]) Int requires len(xs) >= 1 && xs[0] >= 0 && xs[0] <= 100 ensures result >= {i} {{ xs[0] + {i} }}\n"
            ));
        }
        let prog = parse(&src).unwrap();
        let h1 = program_full_hash(&prog);
        let h2 = program_full_hash(&prog);
        assert_eq!(h1, h2, "parallel fixed-chunk program_full_hash must be deterministic");

        let mut src_edited = src.clone();
        src_edited.push_str("pub pure fn extra_fn(x Int) Int { x }\n");
        let prog_edited = parse(&src_edited).unwrap();
        assert_ne!(
            h1,
            program_full_hash(&prog_edited),
            "program_full_hash must change on AST edits"
        );

        let cache_dir = std::env::temp_dir().join(format!(
            "taut_wave6a_summary_cache_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&cache_dir);

        // 1. Cold summary check -> MISS, populates BOTH full cache and compact summary sidecar.
        let (rep_miss, hit1) = check_program_summary_cached_on_disk(&prog, &cache_dir);
        assert!(!hit1, "first summary check should miss");
        assert!(rep_miss.ok, "program should verify cleanly: {:?}", rep_miss.diagnostics);

        let full_dir = cache_dir.join(format!("verify_{}", VERIFY_CACHE_VERSION));
        let summary_dir = cache_dir.join(format!(
            "verify_cli_summary_{}_{}",
            CLI_SUMMARY_CACHE_VERSION, VERIFY_CACHE_VERSION
        ));
        let full_bytes: u64 = std::fs::read_dir(&full_dir)
            .unwrap()
            .filter_map(|e| e.ok())
            .filter(|e| {
                matches!(
                    e.path().extension().and_then(|s| s.to_str()),
                    Some("bin" | "json")
                )
            })
            .map(|e| e.metadata().unwrap().len())
            .sum();
        let summary_bytes: u64 = std::fs::read_dir(&summary_dir)
            .unwrap()
            .filter_map(|e| e.ok())
            .filter(|e| {
                matches!(
                    e.path().extension().and_then(|s| s.to_str()),
                    Some("bin" | "json")
                )
            })
            .map(|e| e.metadata().unwrap().len())
            .sum();
        assert!(
            full_bytes > 0 && summary_bytes > 0 && summary_bytes < full_bytes,
            "summary sidecar ({} bytes) must be strictly smaller than full verify cache ({} bytes)",
            summary_bytes,
            full_bytes
        );

        // 2. Warm summary check -> HIT from compact sidecar with exact proof & summary parity.
        let (rep_sum_hit, hit2) = check_program_summary_cached_on_disk(&prog, &cache_dir);
        assert!(hit2, "second summary check must hit sidecar");
        assert!(rep_sum_hit.ok);
        assert_eq!(rep_sum_hit.proofs.len(), rep_miss.proofs.len());
        assert_eq!(rep_sum_hit.summary.total_proofs, rep_miss.summary.total_proofs);
        assert_eq!(rep_sum_hit.summary.l0_fast_proofs, rep_miss.summary.l0_fast_proofs);
        assert_eq!(rep_sum_hit.summary.l1_smt_proofs, rep_miss.summary.l1_smt_proofs);
        assert_eq!(rep_sum_hit.summary.bounds_checks_elided, rep_miss.summary.bounds_checks_elided);

        // 3. Full codegen check -> HIT with full `mir.hir` & `proved_safe_indices` hydrated cleanly.
        let (rep_full_hit, hit3) = check_program_cached_on_disk_with_opts(&prog, &cache_dir, false);
        assert!(hit3, "full disk check must hit");
        assert_eq!(
            rep_full_hit.proved_safe_indices,
            rep_miss.proved_safe_indices
        );
        assert_eq!(
            rep_full_hit.mir.proved_safe_indices,
            rep_miss.mir.proved_safe_indices
        );
        assert_eq!(
            rep_full_hit.mir.hir.index_ops.len(),
            rep_miss.mir.hir.index_ops.len()
        );

        let _ = std::fs::remove_dir_all(&cache_dir);
    }

    #[test]
    fn def55_lsp_semantic_cache_preserves_cross_file_def_spans_while_cli_shares_across_entrypoints() {
        struct CacheEnvGuard {
            prev_dir: Option<std::ffi::OsString>,
            prev_no_cache: Option<std::ffi::OsString>,
            prev_no_disk: Option<std::ffi::OsString>,
        }
        impl Drop for CacheEnvGuard {
            fn drop(&mut self) {
                unsafe {
                    if let Some(v) = self.prev_dir.take() {
                        std::env::set_var("TAUT_CACHE_DIR", v);
                    } else {
                        std::env::remove_var("TAUT_CACHE_DIR");
                    }
                    if let Some(v) = self.prev_no_cache.take() {
                        std::env::set_var("TAUT_NO_CACHE", v);
                    } else {
                        std::env::remove_var("TAUT_NO_CACHE");
                    }
                    if let Some(v) = self.prev_no_disk.take() {
                        std::env::set_var("TAUT_NO_DISK_CACHE", v);
                    } else {
                        std::env::remove_var("TAUT_NO_DISK_CACHE");
                    }
                }
                clear_fn_mem_cache();
            }
        }
        let uniq = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let tmp = std::env::temp_dir().join(format!(
            "taut_def55_sem_cache_{}_{}",
            std::process::id(),
            uniq
        ));
        let pkg_a = tmp.join("pkg_a");
        let app1 = tmp.join("app1");
        let app2 = tmp.join("app2");
        let cache_dir = tmp.join("cache");
        for d in [&pkg_a, &app1, &app2, &cache_dir] {
            std::fs::create_dir_all(d).unwrap();
        }
        std::fs::write(
            tmp.join("taut.toml"),
            "[package]\nname = \"def55_demo\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        std::fs::write(
            pkg_a.join("pkg_a.taut"),
            r#"pub record Boxed {
    pub val Int
}

impl Boxed {
    pub fn bump(self, d Int) Int { self.val + d }
}

pub fn pick_id[T](x T) T { x }
"#,
        )
        .unwrap();
        std::fs::write(
            pkg_a.join("z_extra.taut"),
            r#"pub fn use_sibling(b Boxed) Int {
    let v = pick_id[Int](b.bump(1))
    v
}
"#,
        )
        .unwrap();
        std::fs::write(
            app1.join("main.taut"),
            "import pkg_a\npub fn main() Int { pkg_a.use_sibling(pkg_a.Boxed { val = 3 }) }\n",
        )
        .unwrap();
        std::fs::write(
            app2.join("main.taut"),
            "import pkg_a\npub fn extra() Int { 1 }\npub fn main() Int { pkg_a.use_sibling(pkg_a.Boxed { val = 7 }) }\n",
        )
        .unwrap();

        let _guard = CacheEnvGuard {
            prev_dir: std::env::var_os("TAUT_CACHE_DIR"),
            prev_no_cache: std::env::var_os("TAUT_NO_CACHE"),
            prev_no_disk: std::env::var_os("TAUT_NO_DISK_CACHE"),
        };
        unsafe {
            std::env::set_var("TAUT_CACHE_DIR", &cache_dir);
            std::env::remove_var("TAUT_NO_CACHE");
            std::env::remove_var("TAUT_NO_DISK_CACHE");
        }
        clear_fn_mem_cache();

        // Entry 1: `app1/main.taut` (pkg_a files get higher file_ids than app1/main.taut)
        let p_app1 = taut_pkg::load_program_with_imports(&app1.join("main.taut")).unwrap();
        // Entry 2: `pkg_a/z_extra.taut` opened directly (z_extra is file_id 0, pkg_a.taut is file_id 1!)
        let p_sib = taut_pkg::load_program_with_imports(&pkg_a.join("z_extra.taut")).unwrap();
        // Entry 3: `app2/main.taut` (second multi-package CLI entrypoint)
        let p_app2 = taut_pkg::load_program_with_imports(&app2.join("main.taut")).unwrap();

        fn find_use_sib(p: &Program) -> &Item {
            p.items
                .iter()
                .find(|it| matches!(it, Item::Fn(f) if f.name == "use_sibling"))
                .expect("use_sibling fn")
        }

        // 1. CLI mode (`collect_semantic == false`) MUST share the exact key across `app1` and `app2`!
        let env_app1 = compute_fn_env_index(&p_app1, &BTreeMap::new());
        let env_app2 = compute_fn_env_index(&p_app2, &BTreeMap::new());
        let cli_k1 = compute_fn_item_key_with_opts(&env_app1, find_use_sib(&p_app1), &p_app1, false);
        let cli_k2 = compute_fn_item_key_with_opts(&env_app2, find_use_sib(&p_app2), &p_app2, false);
        assert_eq!(
            cli_k1, cli_k2,
            "collect_semantic=false must share per-fn keys across distinct entrypoints"
        );

        // 2. LSP mode (`collect_semantic == true`) MUST isolate keys when `file_id` tables differ!
        let sem_k1 = compute_fn_item_key_with_opts(&env_app1, find_use_sib(&p_app1), &p_app1, true);
        let sem_k2 = compute_fn_item_key_with_opts(&env_app2, find_use_sib(&p_app2), &p_app2, true);
        assert_ne!(
            sem_k1, sem_k2,
            "DEF-55: collect_semantic=true must NOT reuse cached semantic keys across different file_id tables"
        );

        // 3. Full LSP `check_program` on `p_app1` then `p_sib`: every cross-file `def_span` inside
        //    `p_sib`'s `semantic.hir` MUST resolve strictly to `pkg_a.taut` (never swapped to `z_extra.taut`!).
        let rep1 = check_program(&p_app1);
        assert!(rep1.ok, "app1 check failed: {:?}", rep1.diagnostics);
        let rep_sib = check_program(&p_sib);
        assert!(rep_sib.ok, "z_extra check failed: {:?}", rep_sib.diagnostics);

        let pkg_a_fid_in_sib = p_sib
            .source_files
            .iter()
            .position(|s| s.ends_with("pkg_a.taut"))
            .expect("pkg_a.taut in p_sib") as u32;
        assert!(
            !rep_sib.semantic.hir.method_calls.is_empty(),
            "expected resolved method call `b.bump(1)` in semantic.hir"
        );
        for mc in rep_sib.semantic.hir.method_calls.values() {
            if mc.method_name == "bump" {
                let def_sp = mc.method_def_span.expect("bump method_def_span");
                assert_eq!(
                    def_sp.file_id, pkg_a_fid_in_sib,
                    "DEF-55: `bump` def_span.file_id must point to pkg_a.taut ({}), got {}",
                    pkg_a_fid_in_sib, def_sp.file_id
                );
            }
        }
        for gc in rep_sib.semantic.hir.generic_calls.values() {
            if gc.callee_name.ends_with("pick_id") {
                let def_sp = gc.callee_def_span.expect("pick_id callee_def_span");
                assert_eq!(
                    def_sp.file_id, pkg_a_fid_in_sib,
                    "DEF-55: `pick_id` def_span.file_id must point to pkg_a.taut ({}), got {}",
                    pkg_a_fid_in_sib, def_sp.file_id
                );
            }
        }

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn incremental_db_p1_05_concurrent_set_file_never_poisons_check_cache() {
        let rev_ok = r#"
pub pure fn f(x Int) Int
    requires x >= 0
    ensures result >= 0
{
    x + 1
}
"#;
        let rev_bad = r#"
pub pure fn f(x Int) Int
    requires x >= 0
    ensures result < 0
{
    x + 1
}
"#;
        let db = IncrementalDb::new();
        db.set_file("race.taut", rev_ok);

        let writer_db = db.clone();
        let writer = std::thread::spawn(move || {
            for i in 0..40 {
                let src = if i % 2 == 0 { rev_bad } else { rev_ok };
                writer_db.set_file("race.taut", src);
                std::thread::yield_now();
            }
        });

        for _ in 0..40 {
            let _ = db.check_file("race.taut").expect("check_file during race");
        }
        writer.join().expect("writer thread");

        // After settling on `rev_ok`, `check_file` MUST return `ok == true` (never poisoned by `rev_bad`).
        db.set_file("race.taut", rev_ok);
        let r_ok = db.check_file("race.taut").expect("settled ok");
        assert!(
            r_ok.ok,
            "P1-05: rev_ok cache entry was poisoned by concurrent rev_bad: {:?}",
            r_ok.diagnostics
        );

        // After settling on `rev_bad`, `check_file` MUST return `ok == false` (never poisoned by `rev_ok`).
        db.set_file("race.taut", rev_bad);
        let r_bad = db.check_file("race.taut").expect("settled bad");
        assert!(
            !r_bad.ok,
            "P1-05: rev_bad cache entry was poisoned by concurrent rev_ok!"
        );
    }

    #[test]
    fn def216_verified_hir_trait_impl_persists_and_hits_warm_disk_cache() {
        let src = r#"
pub trait Drop {
    fn drop(inout self)
}

pub trait Measurable {
    pure fn weight(self) Int
}

pub record Handle {
    pub fd Int
}

impl Handle {
    pub fn drop(inout self) {
        self.fd = -1
    }

    pub pure fn weight(self) Int {
        self.fd
    }
}

impl Drop for Handle {}
impl Measurable for Handle {}

pub fn main() Int {
    var h = Handle { fd = 7 }
    h.weight()
}
"#;
        let prog = parse(src).expect("parse def216 fixture");
        let cache_dir = std::env::temp_dir().join(format!(
            "taut_def216_verify_disk_cache_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&cache_dir);

        let ser_err_before = crate::db_disk::cache_serialization_error_count();

        // 1. Cold full check -> MISS, MUST persist non-empty `verify_<VER>/*.bin` with 0 serialization errors.
        let (rep1, hit1) = check_program_cached_on_disk(&prog, &cache_dir);
        assert!(rep1.ok, "def216 fixture must verify cleanly: {:?}", rep1.diagnostics);
        assert!(!hit1, "cold check must miss");
        assert!(
            !rep1.mir.hir.trait_impl_method_targets.is_empty(),
            "def216 fixture must exercise non-empty VerifiedHir::trait_impl_method_targets"
        );
        let handle_drop = rep1
            .mir
            .hir
            .drop_impls
            .get("Handle")
            .expect("Phase 4.2b: VerifiedHir::drop_impls must record aggregated `impl Drop for Handle {}`");
        assert_eq!(handle_drop.fn_name, "__m__Handle__drop");
        assert!(handle_drop.is_inout_self);
        assert!(!handle_drop.is_enum);
        assert_eq!(
            crate::db_disk::cache_serialization_error_count(),
            ser_err_before,
            "DEF-216: cache persistence must produce zero serialization errors"
        );

        // Verify JSON serialization of `VerifiedHir` & `CheckReport` also succeeds cleanly!
        let hir_json = serde_json::to_vec(&rep1.mir.hir)
            .expect("DEF-216: VerifiedHir with non-empty trait_impl_method_targets must serialize to JSON");
        let hir_rt: taut_syntax::VerifiedHir =
            serde_json::from_slice(&hir_json).expect("DEF-216: VerifiedHir JSON roundtrip");
        assert_eq!(
            hir_rt.trait_impl_method_targets,
            rep1.mir.hir.trait_impl_method_targets
        );
        assert_eq!(hir_rt.drop_impls, rep1.mir.hir.drop_impls);

        let full_dir = cache_dir.join(format!("verify_{}", VERIFY_CACHE_VERSION));
        let full_entries: Vec<_> = std::fs::read_dir(&full_dir)
            .expect("verify_<VER> directory must exist")
            .filter_map(|e| e.ok())
            .filter(|e| e.metadata().map(|m| m.len() > 0).unwrap_or(false))
            .collect();
        assert!(
            !full_entries.is_empty(),
            "DEF-216: verify_{} must contain non-empty persisted cache entry",
            VERIFY_CACHE_VERSION
        );

        // 2. Warm full check (as used by `taut build`) -> MUST HIT!
        let (rep2, hit2) = check_program_cached_on_disk(&prog, &cache_dir);
        assert!(hit2, "DEF-216: warm full check MUST hit persisted disk cache!");
        assert!(rep2.ok);
        assert_eq!(
            rep2.mir.hir.trait_impl_method_targets,
            rep1.mir.hir.trait_impl_method_targets,
            "DEF-216: warm disk cache hit must preserve trait_impl_method_targets verbatim"
        );
        assert_eq!(
            rep2.mir.hir.drop_impls,
            rep1.mir.hir.drop_impls,
            "Phase 4.2b: warm disk cache hit must preserve VerifiedHir::drop_impls verbatim"
        );

        let _ = std::fs::remove_dir_all(&cache_dir);
    }
