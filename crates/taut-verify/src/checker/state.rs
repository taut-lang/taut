use super::*;

/// Immutable program-wide declaration, symbol, trait/impl, purity, linearity, and package-visibility tables.
/// Shared across parallel verification workers via O(1) `Arc::clone` and released once item checking ends.
pub(crate) struct TypeDefsState {
    pub(crate) type_aliases: Arc<BTreeMap<String, TypeAliasDecl>>,
    /// Distinct `(type_name, ctor_name)` pairs (`from`/`new`) overridden by user-defined `impl`
    /// methods so L0/SMT never assume `T.new(x) == x` for a custom constructor.
    pub(crate) overridden_distinct_ctors: Arc<BTreeSet<(String, String)>>,
    pub(crate) records: Arc<BTreeMap<String, RecordDecl>>,
    pub(crate) enums: Arc<BTreeMap<String, EnumDecl>>,
    pub(super) enum_variants: Arc<BTreeMap<String, VariantInfo>>,
    /// All enums defining each unqualified variant name (`DEF-140` import-order-invariant resolution).
    pub(super) enum_variants_by_name: Arc<BTreeMap<String, Vec<VariantInfo>>>,
    pub(crate) bitfields: Arc<BTreeMap<String, BitfieldDecl>>,
    pub(crate) unions: Arc<BTreeMap<String, UnionDecl>>,
    pub(crate) extern_fns: Arc<BTreeMap<String, ExternFnDecl>>,
    pub(crate) consts: Arc<BTreeMap<String, (ConstDecl, Option<i64>, Option<f64>)>>,
    pub(crate) layout: Arc<LayoutEngine>,
    pub(crate) interfaces: Arc<BTreeMap<String, InterfaceDecl>>,
    pub(crate) inherent_methods: Arc<BTreeMap<(String, String), Vec<FnDecl>>>,
    /// Full (unstripped, `Self`-substituted) inherent method bodies retained ONLY for
    /// `(TargetType, method_name)` pairs aggregated by an empty/partial `impl Trait for Type {}` (`D-76`).
    pub(crate) aggregated_inherent_bodies: Arc<BTreeMap<(String, String), Vec<FnDecl>>>,
    /// Full (unstripped, `Self`-substituted) pure trait-impl & inherent method bodies retained for
    /// instantiating and verifying `@verify.law` obligations on `impl Trait for Type`.
    /// Tuple format: `(trait_name_or_empty_for_inherent, full_fn_decl)`.
    pub(crate) trait_law_method_bodies: Arc<BTreeMap<(String, String), Vec<(String, FnDecl)>>>,
    pub(crate) interface_impls: Arc<BTreeSet<(String, String)>>,
    /// `(TargetType, SourceType)` pairs with `impl From[SourceType] for TargetType`.
    pub(crate) from_impls: Arc<BTreeSet<(String, String)>>,
    /// `(TargetType, SourceType) -> (substituted FnDecl, canonical lowered sym)` for `impl From[S] for T`.
    pub(crate) from_impl_decls: Arc<BTreeMap<(String, String), (FnDecl, String)>>,
    /// `(TargetType, SourceType)` pairs with `impl TryFrom[SourceType] for TargetType`.
    pub(crate) try_from_impls: Arc<BTreeSet<(String, String)>>,
    /// `(TargetType, SourceType) -> (substituted FnDecl, canonical lowered sym)` for `impl TryFrom[S] for T`.
    pub(crate) try_from_impl_decls: Arc<BTreeMap<(String, String), (FnDecl, String)>>,
    pub(crate) impl_methods: Arc<BTreeMap<(String, String), Vec<(String, FnDecl)>>>,
    /// Associated type bindings: `(TypeName, assoc_name) -> (impl_type_params, raw_assoc_ty)`
    pub(crate) type_assoc_types: Arc<BTreeMap<(String, String), (Vec<String>, TypeExpr)>>,
    pub(crate) pure_fns: Arc<BTreeMap<String, FnDecl>>,
    pub(crate) pure_fn_overloads: Arc<BTreeMap<String, Vec<FnDecl>>>,
    /// Strongly connected components of recursive functions (self-recursive or mutually recursive).
    pub(crate) recursive_sccs: Arc<BTreeMap<String, usize>>,
    /// User-defined functions/methods that may diverge; forbidden in erased ghost/proof contexts (`E0433`).
    pub(crate) non_total_fns: Arc<BTreeSet<String>>,
    pub(crate) no_heap_fns: Arc<BTreeSet<String>>,
    pub(crate) fip_fns: Arc<BTreeSet<String>>,
    pub(crate) linear_records: Arc<BTreeSet<String>>,
    /// Per-variant linear payload types for enums carrying linear records/values.
    pub(crate) linear_enum_payloads: Arc<BTreeMap<(String, String), Vec<Option<String>>>>,
    /// Enums where EVERY variant carries at least one linear payload (e.g. `TxStep`).
    pub(crate) all_variants_linear_enums: Arc<BTreeSet<String>>,
    pub(crate) must_use_types: Arc<BTreeMap<String, Option<String>>>,
    pub(crate) all_fns: Arc<BTreeMap<String, FnDecl>>,
    pub(crate) fn_overloads: Arc<BTreeMap<String, Vec<FnDecl>>>,
    /// `(fn_name, (file_id, start, end)) -> canonical lowered symbol` for authoritative `VerifiedHir.generic_calls`.
    pub(crate) fn_lowered_syms: Arc<BTreeMap<(String, (u32, usize, usize)), String>>,
    /// `(target_head, method_name, (file_id, start, end)) -> canonical lowered symbol` for authoritative `VerifiedHir.method_calls` / `op_calls`.
    pub(crate) method_lowered_syms: Arc<BTreeMap<(String, String, (u32, usize, usize)), String>>,
    /// Private module-local functions inferred pure via call-graph fixed-point analysis.
    pub(crate) inferred_pure_fns: Arc<BTreeSet<String>>,
    /// Private module-local inherent `impl` methods inferred pure via fixed-point analysis.
    pub(crate) inferred_pure_methods: Arc<BTreeSet<(String, String)>>,
    /// Functions automatically classified as ghost-only (0-byte erased at runtime).
    pub(crate) inferred_ghost_fns: Arc<BTreeSet<String>>,
    /// Unique `(file_id, start, end)` spans of Layer-3 `proof fn`s whose De Bruijn LCF proof scripts succeeded.
    pub(crate) verified_layer3_proof_spans: Arc<BTreeSet<(u32, usize, usize)>>,
    /// Exact `(file_id, start, end)` spans of ALL erased Layer-3 proof functions/methods
    /// (both explicit `@proof.fn` and pure tactic-only bodies), captured BEFORE `strip_fn_body`
    /// so stripped call-site signatures (`fn_overloads` / `inherent_methods`) still enforce
    /// the Layer-3 verification & Peano `Nat` (`E0752`) gates.
    pub(crate) erased_layer3_proof_spans: Arc<BTreeSet<(u32, usize, usize)>>,
    /// Inferred precise `modifies` frame summaries: `fn_key -> (param_name -> ParamModifies)`.
    pub(crate) fn_modifies: Arc<BTreeMap<String, BTreeMap<String, ParamModifies>>>,
    pub(crate) async_fns: Arc<BTreeSet<String>>,
    pub(crate) file_packages: Arc<Vec<u32>>,
    pub(crate) file_pkg_roots: Arc<Vec<u32>>,
    pub(crate) source_files: Arc<Vec<String>>,
    pub(crate) lean_bridge_program: Option<Arc<Program>>,
    pub(crate) test_file_ids: Arc<BTreeSet<u32>>,
    pub(crate) file_visibility: Arc<Vec<FileVisibility>>,
    /// Trusted resolver-produced `@embed` directory facts bound to exact declaration identity.
    pub(crate) embedded_dir_consts: Arc<BTreeMap<String, taut_syntax::EmbeddedDirConstMeta>>,
    /// Constant names declared more than once in `program.items` (never eligible for trusted embed seeding).
    pub(crate) duplicate_const_names: Arc<BTreeSet<String>>,
    /// Function names -> set of parameter indices whose `fn(...)` callback is invoked
    /// strictly once on every non-diverging path (outside loops) and never escapes.
    pub(crate) single_shot_hof_params: Arc<BTreeMap<String, BTreeSet<usize>>>,
    /// Function names -> set of parameter indices whose `fn(...)` callback is proven non-escaping
    /// by `taut_syntax::closure_mono::compute_non_escaping_hof_slots` (0-alloc closure specialization).
    pub(crate) non_escaping_hof_slots: Arc<BTreeMap<String, BTreeSet<usize>>>,
    /// Function names referenced by `@verify.model_check(...)` protocols (exempt from `W0451`).
    pub(crate) model_check_fns: Arc<BTreeSet<String>>,
    /// `file_id`s belonging to `std/prelude/prelude.taut` (always visible unless `no_prelude`).
    pub(crate) prelude_file_ids: Arc<BTreeSet<u32>>,
    /// `true` when any item in the program opted out of implicit prelude resolution via `@no_prelude`.
    pub(crate) no_prelude: bool,
    /// Target pointer width in bits (`32` for Wasm32/Cortex-M/ARM32, `64` otherwise) for `ISize`/`USize` (`D-80`).
    pub(crate) ptr_width_bits: u8,
}

impl TypeDefsState {
    pub(crate) fn clone_for_worker(&self) -> Self {
        Self {
            type_aliases: Arc::clone(&self.type_aliases),
            overridden_distinct_ctors: Arc::clone(&self.overridden_distinct_ctors),
            records: Arc::clone(&self.records),
            enums: Arc::clone(&self.enums),
            enum_variants: Arc::clone(&self.enum_variants),
            enum_variants_by_name: Arc::clone(&self.enum_variants_by_name),
            bitfields: Arc::clone(&self.bitfields),
            unions: Arc::clone(&self.unions),
            extern_fns: Arc::clone(&self.extern_fns),
            consts: Arc::clone(&self.consts),
            layout: Arc::clone(&self.layout),
            interfaces: Arc::clone(&self.interfaces),
            inherent_methods: Arc::clone(&self.inherent_methods),
            aggregated_inherent_bodies: Arc::clone(&self.aggregated_inherent_bodies),
            trait_law_method_bodies: Arc::clone(&self.trait_law_method_bodies),
            interface_impls: Arc::clone(&self.interface_impls),
            from_impls: Arc::clone(&self.from_impls),
            from_impl_decls: Arc::clone(&self.from_impl_decls),
            try_from_impls: Arc::clone(&self.try_from_impls),
            try_from_impl_decls: Arc::clone(&self.try_from_impl_decls),
            impl_methods: Arc::clone(&self.impl_methods),
            type_assoc_types: Arc::clone(&self.type_assoc_types),
            pure_fns: Arc::clone(&self.pure_fns),
            pure_fn_overloads: Arc::clone(&self.pure_fn_overloads),
            recursive_sccs: Arc::clone(&self.recursive_sccs),
            non_total_fns: Arc::clone(&self.non_total_fns),
            no_heap_fns: Arc::clone(&self.no_heap_fns),
            fip_fns: Arc::clone(&self.fip_fns),
            linear_records: Arc::clone(&self.linear_records),
            linear_enum_payloads: Arc::clone(&self.linear_enum_payloads),
            all_variants_linear_enums: Arc::clone(&self.all_variants_linear_enums),
            must_use_types: Arc::clone(&self.must_use_types),
            all_fns: Arc::clone(&self.all_fns),
            fn_overloads: Arc::clone(&self.fn_overloads),
            fn_lowered_syms: Arc::clone(&self.fn_lowered_syms),
            method_lowered_syms: Arc::clone(&self.method_lowered_syms),
            inferred_pure_fns: Arc::clone(&self.inferred_pure_fns),
            inferred_pure_methods: Arc::clone(&self.inferred_pure_methods),
            inferred_ghost_fns: Arc::clone(&self.inferred_ghost_fns),
            verified_layer3_proof_spans: Arc::clone(&self.verified_layer3_proof_spans),
            erased_layer3_proof_spans: Arc::clone(&self.erased_layer3_proof_spans),
            fn_modifies: Arc::clone(&self.fn_modifies),
            async_fns: Arc::clone(&self.async_fns),
            file_packages: Arc::clone(&self.file_packages),
            file_pkg_roots: Arc::clone(&self.file_pkg_roots),
            source_files: Arc::clone(&self.source_files),
            lean_bridge_program: self.lean_bridge_program.as_ref().map(Arc::clone),
            test_file_ids: Arc::clone(&self.test_file_ids),
            file_visibility: Arc::clone(&self.file_visibility),
            embedded_dir_consts: Arc::clone(&self.embedded_dir_consts),
            duplicate_const_names: Arc::clone(&self.duplicate_const_names),
            single_shot_hof_params: Arc::clone(&self.single_shot_hof_params),
            non_escaping_hof_slots: Arc::clone(&self.non_escaping_hof_slots),
            model_check_fns: Arc::clone(&self.model_check_fns),
            prelude_file_ids: Arc::clone(&self.prelude_file_ids),
            no_prelude: self.no_prelude,
            ptr_width_bits: self.ptr_width_bits,
        }
    }

    pub(crate) fn release_readonly_tables(&mut self) {
        self.type_aliases = Arc::new(BTreeMap::new());
        self.overridden_distinct_ctors = Arc::new(BTreeSet::new());
        self.records = Arc::new(BTreeMap::new());
        self.enums = Arc::new(BTreeMap::new());
        self.enum_variants = Arc::new(BTreeMap::new());
        self.enum_variants_by_name = Arc::new(BTreeMap::new());
        self.bitfields = Arc::new(BTreeMap::new());
        self.unions = Arc::new(BTreeMap::new());
        self.extern_fns = Arc::new(BTreeMap::new());
        self.consts = Arc::new(BTreeMap::new());
        self.layout = Arc::new(LayoutEngine::default());
        self.interfaces = Arc::new(BTreeMap::new());
        self.inherent_methods = Arc::new(BTreeMap::new());
        self.aggregated_inherent_bodies = Arc::new(BTreeMap::new());
        self.trait_law_method_bodies = Arc::new(BTreeMap::new());
        self.interface_impls = Arc::new(BTreeSet::new());
        self.from_impls = Arc::new(BTreeSet::new());
        self.from_impl_decls = Arc::new(BTreeMap::new());
        self.try_from_impls = Arc::new(BTreeSet::new());
        self.try_from_impl_decls = Arc::new(BTreeMap::new());
        self.impl_methods = Arc::new(BTreeMap::new());
        self.type_assoc_types = Arc::new(BTreeMap::new());
        self.pure_fns = Arc::new(BTreeMap::new());
        self.pure_fn_overloads = Arc::new(BTreeMap::new());
        self.recursive_sccs = Arc::new(BTreeMap::new());
        self.non_total_fns = Arc::new(BTreeSet::new());
        self.no_heap_fns = Arc::new(BTreeSet::new());
        self.fip_fns = Arc::new(BTreeSet::new());
        self.linear_records = Arc::new(BTreeSet::new());
        self.linear_enum_payloads = Arc::new(BTreeMap::new());
        self.all_variants_linear_enums = Arc::new(BTreeSet::new());
        self.must_use_types = Arc::new(BTreeMap::new());
        self.all_fns = Arc::new(BTreeMap::new());
        self.fn_overloads = Arc::new(BTreeMap::new());
        self.fn_lowered_syms = Arc::new(BTreeMap::new());
        self.method_lowered_syms = Arc::new(BTreeMap::new());
        self.inferred_pure_fns = Arc::new(BTreeSet::new());
        self.inferred_pure_methods = Arc::new(BTreeSet::new());
        self.inferred_ghost_fns = Arc::new(BTreeSet::new());
        self.verified_layer3_proof_spans = Arc::new(BTreeSet::new());
        self.erased_layer3_proof_spans = Arc::new(BTreeSet::new());
        self.fn_modifies = Arc::new(BTreeMap::new());
        self.async_fns = Arc::new(BTreeSet::new());
        self.single_shot_hof_params = Arc::new(BTreeMap::new());
        self.non_escaping_hof_slots = Arc::new(BTreeMap::new());
        self.lean_bridge_program = None;
    }
}

/// Read-only SMT translation metadata plus verifier execution-mode flags.
pub(crate) struct SmtConfigState {
    pub(crate) smt_pure_fns: Arc<BTreeMap<String, FnDecl>>,
    pub(crate) smt_pure_overloads: Arc<BTreeMap<String, Vec<String>>>,
    pub(crate) smt_pure_methods: Arc<BTreeMap<(String, String), Vec<String>>>,
    pub(crate) smt_pure_method_names: Arc<BTreeSet<String>>,
    pub(crate) smt_pure_span_to_key: Arc<HashMap<Span, String>>,
    pub(crate) smt_float_fns: Arc<BTreeMap<String, crate::smt::SmtSort>>,
    pub(crate) smt_fn_param_sorts: Arc<BTreeMap<String, Vec<crate::smt::SmtSort>>>,
    pub(crate) smt_const_ints: Arc<BTreeMap<String, i64>>,
    pub(crate) smt_const_int_kinds: Arc<BTreeMap<String, ScalarKind>>,
    pub(crate) smt_bitfields: Arc<BTreeMap<String, taut_syntax::layout::BitfieldLayout>>,
    pub(crate) adt_registry: Arc<crate::smt::SmtAdtRegistry>,
    pub(crate) collect_semantic: bool,
    pub(crate) retain_fn_mem_cache: bool,
    pub(crate) record_kernel_witnesses: bool,
    pub(crate) is_worker: bool,
    pub(crate) collect_pkg_meta: bool,
    /// Opt-in `--audit-specs` hook: check branch/arm reachability (`W0463`) inside `CheckerCtx`.
    /// Default `false` so normal `taut check` pays zero overhead.
    pub(crate) audit_branch_reachability: bool,
    /// When `true`, `check_fn` exits right after checking `alpha_body` (skipping `ensures`,
    /// Lean 4 bridge, linear/GPU checks, and Spacer retries) for fast `--audit-specs` passes.
    pub(crate) branch_audit_only: bool,
    /// AST `NodeId`s produced by parser desugaring (e.g. `?.`/`??`), skipped by `W0463`.
    pub(crate) audit_desugared_nodes: Arc<BTreeSet<NodeId>>,
}

impl SmtConfigState {
    pub(crate) fn clone_for_worker(&self) -> Self {
        Self {
            smt_pure_fns: Arc::clone(&self.smt_pure_fns),
            smt_pure_overloads: Arc::clone(&self.smt_pure_overloads),
            smt_pure_methods: Arc::clone(&self.smt_pure_methods),
            smt_pure_method_names: Arc::clone(&self.smt_pure_method_names),
            smt_pure_span_to_key: Arc::clone(&self.smt_pure_span_to_key),
            smt_float_fns: Arc::clone(&self.smt_float_fns),
            smt_fn_param_sorts: Arc::clone(&self.smt_fn_param_sorts),
            smt_const_ints: Arc::clone(&self.smt_const_ints),
            smt_const_int_kinds: Arc::clone(&self.smt_const_int_kinds),
            smt_bitfields: Arc::clone(&self.smt_bitfields),
            adt_registry: Arc::clone(&self.adt_registry),
            collect_semantic: self.collect_semantic,
            retain_fn_mem_cache: self.retain_fn_mem_cache,
            record_kernel_witnesses: self.record_kernel_witnesses,
            is_worker: true,
            collect_pkg_meta: false,
            audit_branch_reachability: self.audit_branch_reachability,
            branch_audit_only: self.branch_audit_only,
            audit_desugared_nodes: Arc::clone(&self.audit_desugared_nodes),
        }
    }

    pub(crate) fn release_readonly_tables(&mut self) {
        self.smt_pure_fns = Arc::new(BTreeMap::new());
        self.smt_pure_overloads = Arc::new(BTreeMap::new());
        self.smt_pure_methods = Arc::new(BTreeMap::new());
        self.smt_pure_method_names = Arc::new(BTreeSet::new());
        self.smt_pure_span_to_key = Arc::new(HashMap::new());
        self.smt_float_fns = Arc::new(BTreeMap::new());
        self.smt_fn_param_sorts = Arc::new(BTreeMap::new());
        self.smt_const_ints = Arc::new(BTreeMap::new());
        self.smt_const_int_kinds = Arc::new(BTreeMap::new());
        self.smt_bitfields = Arc::new(BTreeMap::new());
        self.adt_registry = Arc::new(crate::smt::SmtAdtRegistry::default());
    }
}

/// Active per-function checking, linear/effect, scope, and SSA scratch state.
/// Reset cleanly after verifying each function/method so capacities never accumulate.
/// Branch-local verification context snapshotted at a `.Variant` leaf during `check_expr`,
/// so deferred expected-type resolution validates payload refinements and variant `where`
/// predicates against exact flow-sensitive branch facts (e.g. `if n > 0 { .Positive { n } }`).
#[derive(Clone)]
pub(crate) struct DotVariantSiteEnv {
    pub(crate) env: L0Env,
    pub(crate) smt_int_vars: BTreeSet<String>,
    pub(crate) smt_premises: Vec<(Expr, BTreeMap<String, String>)>,
    pub(crate) var_types: BTreeMap<String, TypeExpr>,
}

/// Reason a callee left a return value or `inout` target unconstrained in SMT (`Phase 3A.2`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum AbstractCalleeReason {
    MissingEnsures,
    Opaque,
    Extern,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct AbstractCalleeInfo {
    pub(crate) callee_name: String,
    pub(crate) reason: AbstractCalleeReason,
    pub(crate) is_inout: bool,
}

#[derive(Default)]
pub(crate) struct FnCheckState {
    pub(crate) cur_fn_name: Option<String>,
    pub(crate) cur_fn_span: Option<Span>,
    /// Active function's explicit `decreases` clauses: `(original_measure_expr, entry_snapshot_var)`.
    pub(crate) cur_fn_decreases: Vec<(Expr, String)>,
    pub(crate) cur_adt_vars: BTreeMap<String, String>,
    /// Outermost Taut type head name per variable/dotted-field (`var -> TypeName`) for SMT pure method dispatch (`DEF-191`).
    pub(crate) cur_var_type_names: BTreeMap<String, String>,
    /// Strict structural ADT subterm relation within active `match` arms: `subterm_var -> parent_var`.
    pub(crate) cur_adt_subterms: BTreeMap<String, String>,
    /// Local variables declared inside the current ghost / scoped `assert { ... }` block.
    pub(crate) cur_ghost_local_vars: BTreeSet<String>,
    /// Active unsealed invariant-bearing record variables (`D-65`).
    pub(crate) cur_unsealed_records:
        BTreeMap<String, (RecordDecl, Span, Vec<(Expr, BTreeMap<String, String>)>)>,
    /// Deferred parent-record `where` checks for OOP sequence/Bytes mutations (`apply_oop_seq_mut`).
    pub(crate) cur_defer_field_inv_check: bool,
    pub(crate) pending_inout_field_inv_checks: Vec<(Expr, String)>,
    pub(crate) cur_type_params: BTreeSet<String>,
    pub(crate) cur_type_param_bounds: BTreeMap<String, Vec<String>>,
    pub(crate) in_unsafe: bool,
    pub(crate) in_ghost: bool,
    pub(crate) in_wrapping: bool,
    pub(crate) in_trait_law_check: bool,
    pub(crate) cur_revealed_fns: BTreeSet<String>,
    pub(crate) cur_ghost_view_sorts: BTreeMap<String, crate::smt::SmtSort>,
    pub(crate) loop_stack: Vec<(Option<String>, bool)>, // (label, is_value_loop)
    pub(crate) in_critical_section: Option<&'static str>,
    pub(crate) cur_io_caps: Option<BTreeSet<String>>,
    /// Effect polymorphism parameter names declared on the enclosing function (e.g. `E` from `[effect E]`).
    pub(crate) cur_effect_params: BTreeSet<String>,
    /// True when the enclosing function carries `@verify.checkfree` (inherited by inline lambdas for L1 safety).
    pub(crate) cur_fn_is_checkfree: bool,
    pub(crate) active_phases: Vec<String>,
    pub(crate) ssa_counter: usize,
    pub(crate) cur_float_sorts: BTreeMap<String, crate::smt::SmtSort>,
    pub(crate) cur_bool_vars: BTreeSet<String>,
    pub(crate) cur_uint64_vars: BTreeSet<String>,
    pub(crate) cur_int_var_kinds: BTreeMap<String, ScalarKind>,
    pub(crate) cur_elem_int_kinds: BTreeMap<String, ScalarKind>,
    pub(crate) cur_array_elem_sorts: BTreeMap<String, crate::smt::SmtArrayElemSort>,
    pub(crate) cur_map_vars: BTreeSet<String>,
    pub(crate) cur_non_reflexive_eq_vars: BTreeSet<String>,
    pub(crate) cur_shadowed_consts: BTreeSet<String>,
    pub(crate) cur_used_idents: BTreeSet<String>,
    pub(crate) cur_call_ret_syms: BTreeMap<(usize, usize), String>,
    pub(crate) cur_resolved_calls: BTreeMap<(usize, usize), FnDecl>,
    pub(crate) cur_outer_mutable_vars: BTreeSet<String>,
    pub(crate) cur_closure_mutated_vars: BTreeSet<String>,
    pub(crate) cur_file_id: u32,
    pub(crate) cur_proof_inst: Option<String>,
    pub(crate) cur_inferred_ensures: Vec<Expr>,
    /// Sound post-check L0 integer intervals for checked compound expressions (`if`/`match`/`block`),
    /// keyed strictly by valid `NodeId` (`NodeId::DUMMY` is never stored or queried; wrapping contexts clear).
    pub(crate) expr_abs_ints: HashMap<NodeId, AbsInt>,
    /// Per-function memoized concrete `TypeExpr`s for compound expressions checked in the active
    /// function (avoids O(depth^2) re-inference while staying strictly isolated across functions
    /// and trait default methods that share `NodeId`s).
    pub(crate) cur_expr_types: HashMap<NodeId, TypeExpr>,
    /// True when the enclosing `impl` block carries `@allow(redundant_check)` (`W0451`).
    pub(crate) cur_allow_redundant_check: bool,
    /// True when the enclosing `impl` block carries `@deny(wildcard_match)` (`E0302`).
    pub(crate) cur_deny_wildcard_match: bool,
    /// True when the enclosing `impl` or `fn` carries `@allow(unreachable_branch)` (`W0463`).
    pub(crate) cur_allow_unreachable_branch: bool,
    /// True while actively recording `W0463` unreachable-branch findings in the current branch.
    pub(crate) cur_branch_audit_active: bool,
    /// Immutable `let r = p.raw()` bindings -> originating `@distinct` type (`W0451` tracking).
    pub(crate) cur_distinct_raw_origins: BTreeMap<String, TypeExpr>,
    /// Unproved narrowing/sign-changing `as` integer casts encountered in the current function
    /// (reported as `E0622` when `@verify.checkfree` is active).
    pub(crate) cur_unproved_narrow_casts: Vec<(NodeId, Span, String)>,
    /// Checker-resolved RHS `TypeExpr` for `Stmt::LetRecord` (keyed by valid `value.id`), so
    /// `mir_linear` inspects concrete instantiated generic args (e.g. `Box[Token]`).
    pub(crate) cur_let_record_rhs_tys: HashMap<NodeId, TypeExpr>,
    /// Deferred per-function L1 safety obligations (bounds-check elision & `@verify.checkfree`
    /// overflow/shift/div checks) discharged conjunctively before Step 6.
    pub(super) pending_l1_safety: Vec<super::smt_batch::PendingL1SafetyObligation>,
    /// Target-typed `.Variant` expressions visited during the current function check;
    /// any entry still unresolved at end-of-function fails closed (`E0205`).
    pub(crate) cur_pending_dot_variants: Vec<(NodeId, Span, String)>,
    /// `.Variant` `NodeId`s for which a type-resolution diagnostic was already emitted
    /// (prevents duplicate diagnostics from outer checks or end-of-fn sweep).
    pub(crate) cur_reported_dot_variants: BTreeSet<NodeId>,
    /// Branch-local L0/SMT/type snapshots captured when `check_expr` visits each `.Variant` leaf.
    pub(crate) cur_dot_variant_envs: BTreeMap<NodeId, DotVariantSiteEnv>,
    /// True during a speculative Z3 Spacer CHC invariant-synthesis retry (prevents recursion).
    pub(crate) in_spacer_retry: bool,
    /// Candidate invariants synthesized by Z3 Spacer keyed by `(while_span.start, while_span.end)`.
    /// Always independently verified by `check_stmt_while` Base Case + Inductive Step (zero-TCB).
    pub(crate) spacer_loop_invs: BTreeMap<(usize, usize), Vec<Expr>>,
    /// Pre-loop snapshots of pure-scalar `while` loops visited in the current function.
    pub(super) spacer_loop_snapshots: Vec<super::helpers_loops_spacer::SpacerLoopSnapshot>,
    /// True when the active function's `ensures` are already handled (discharged or failed closed)
    /// by the Lean 4 bridge (`@verify.lean` or receipt-verified `@verify.pin`), so early `return`s
    /// skip redundant L0/L1 `check_ensures`.
    pub(crate) cur_fn_handled_by_lean: bool,
    /// True when the active function is in `LeanVerifyAction::FallbackAfterL0L1` mode so early
    /// `return` `ensures` failures are captured for `finalize_lean4_fallback_failure`.
    pub(crate) cur_fn_lean_fallback_active: bool,
    /// Captured early-`return` `ensures` diagnostics collected during `FallbackAfterL0L1`.
    pub(crate) cur_fn_early_return_ensures_diags: Vec<Diagnostic>,
    /// Deterministic per-`ObligationKind` ordinal counter within the current function (`Phase 3A.2`).
    pub(crate) cur_obligation_ordinals: BTreeMap<ObligationKind, u32>,
    /// Unconstrained/uninterpreted callee spans `(start, end) -> AbstractCalleeInfo` in current fn.
    pub(crate) cur_abstract_call_spans: BTreeMap<(usize, usize), AbstractCalleeInfo>,
    /// Variables / dotted fields whose SMT value depends on an unconstrained/uninterpreted callee.
    pub(crate) cur_abstract_vars: BTreeMap<String, Vec<AbstractCalleeInfo>>,
    /// Canonical `inout` parameter names with entry-state `old__*` snapshots (`D-78` Phase 3A.3).
    pub(crate) cur_old_roots: BTreeSet<String>,
    /// Canonical non-`inout` immutable parameter names safe to reference inside `old(...)`.
    pub(crate) cur_immutable_vars: BTreeSet<String>,
    /// Entry-state array snapshots (`__arr__old__*`) declared as `SmtSort::IntArray` in `SmtQuery`.
    pub(crate) cur_old_arr_vars: BTreeSet<String>,
    /// True when the active function (or a callee contract it instantiated) uses `list_view(...)`.
    pub(crate) cur_uses_list_view: bool,
    /// Variant-conditional `ensures` (`match result { Ok(v) => P, Err(_) => Q }`) keyed by call-ret
    /// symbol or bound `Result`/`Option` local variable name (`DEF-233`).
    pub(crate) cur_variant_ensures: BTreeMap<String, Vec<(String, Option<String>, Expr)>>,
    /// Unwrapped payload postconditions produced by `?` (`ExprKind::Try`) keyed by `__try_ret_*` symbol.
    pub(crate) cur_try_unwrapped_preds: BTreeMap<String, Vec<(Option<String>, Expr)>>,
    /// Concrete component types (record fields / enum payloads) whose verified `@verify.law`
    /// axioms are composed during `verify_impl_laws`: `component_ty -> expanded_trait_names`.
    pub(crate) cur_law_component_types: BTreeMap<String, Vec<String>>,
}

impl FnCheckState {
    pub(crate) fn reset_per_fn_scratch(&mut self) {
        self.cur_fn_name = None;
        self.cur_fn_span = None;
        self.cur_fn_decreases = Vec::new();
        self.cur_adt_vars = BTreeMap::new();
        self.cur_var_type_names = BTreeMap::new();
        self.cur_adt_subterms = BTreeMap::new();
        self.cur_ghost_local_vars = BTreeSet::new();
        self.cur_unsealed_records.clear();
        self.cur_defer_field_inv_check = false;
        self.pending_inout_field_inv_checks.clear();
        self.cur_type_params = BTreeSet::new();
        self.cur_type_param_bounds = BTreeMap::new();
        self.cur_revealed_fns = BTreeSet::new();
        self.cur_ghost_view_sorts = BTreeMap::new();
        self.loop_stack = Vec::new();
        self.cur_io_caps = None;
        self.active_phases = Vec::new();
        self.cur_float_sorts = BTreeMap::new();
        self.cur_bool_vars = BTreeSet::new();
        self.cur_uint64_vars = BTreeSet::new();
        self.cur_int_var_kinds = BTreeMap::new();
        self.cur_elem_int_kinds = BTreeMap::new();
        self.cur_array_elem_sorts = BTreeMap::new();
        self.cur_map_vars = BTreeSet::new();
        self.cur_non_reflexive_eq_vars = BTreeSet::new();
        self.in_wrapping = false;
        self.cur_shadowed_consts = BTreeSet::new();
        self.cur_used_idents = BTreeSet::new();
        self.cur_call_ret_syms = BTreeMap::new();
        self.cur_resolved_calls = BTreeMap::new();
        self.cur_outer_mutable_vars = BTreeSet::new();
        self.cur_closure_mutated_vars = BTreeSet::new();
        self.cur_inferred_ensures = Vec::new();
        self.expr_abs_ints.clear();
        self.cur_expr_types.clear();
        self.cur_allow_unreachable_branch = false;
        self.cur_branch_audit_active = false;
        self.cur_distinct_raw_origins.clear();
        self.cur_pending_dot_variants.clear();
        self.cur_reported_dot_variants.clear();
        self.cur_dot_variant_envs.clear();
        self.cur_unproved_narrow_casts.clear();
        self.cur_let_record_rhs_tys.clear();
        self.pending_l1_safety.clear();
        self.in_spacer_retry = false;
        self.spacer_loop_invs.clear();
        self.spacer_loop_snapshots.clear();
        self.cur_fn_handled_by_lean = false;
        self.cur_law_component_types.clear();
        self.cur_fn_lean_fallback_active = false;
        self.cur_fn_early_return_ensures_diags.clear();
        self.cur_obligation_ordinals.clear();
        self.cur_abstract_call_spans.clear();
        self.cur_abstract_vars.clear();
        self.cur_old_roots.clear();
        self.cur_immutable_vars.clear();
        self.cur_old_arr_vars.clear();
        self.cur_uses_list_view = false;
        self.cur_variant_ensures.clear();
        self.cur_try_unwrapped_preds.clear();
    }
}

/// Accumulated verification outputs (proofs, diagnostics, HIR, semantic maps, `.tautmeta` counters).
#[derive(Default)]
pub(crate) struct ProofAccumState {
    pub(crate) fip_verified_fns: BTreeSet<String>,
    pub(crate) arena_verified_fns: BTreeSet<String>,
    pub(crate) no_cow_fns: BTreeSet<String>,
    pub(crate) checkfree_verified_fns: BTreeSet<String>,
    pub(crate) proved_safe_indices: ProofSet,
    pub(crate) proved_no_overflow: ProofSet,
    pub(crate) proved_nonzero_divs: ProofSet,
    pub(crate) farkas_kernel_audited: usize,
    pub(crate) kernel_witnesses: Vec<(String, taut_prove::proof_kernel::KernelRule)>,
    pub(crate) infallible_casts: ProofSet,
    pub(crate) refine_cast_types: BTreeMap<NodeId, TypeExpr>,
    pub(crate) hir: VerifiedHir,
    pub(crate) pending_generic_insts: BTreeMap<String, (String, BTreeMap<String, TypeExpr>)>,
    pub(crate) semantic_local_types: BTreeMap<u64, String>,
    pub(crate) semantic_scopes: Vec<ScopedVarTypes>,
    pub(crate) semantic_expr_end_types: BTreeMap<u64, String>,
    pub(crate) semantic_binding_defs: Vec<ScopedBindingDef>,
    pub(crate) non_escaping_vars: BTreeMap<String, BTreeSet<String>>,
    pub(crate) stack_promotable_vars: BTreeMap<String, BTreeSet<String>>,
    pub(crate) gpu_graphs: Vec<taut_syntax::GpuGraphPlan>,
    pub(crate) kernel_dispatch_contracts:
        BTreeMap<String, Result<taut_syntax::GpuDispatchContract, String>>,
    pub(crate) bf16_shader_items: BTreeSet<String>,
    pub(crate) fn_summaries: BTreeMap<String, MirFnSummary>,
    pub(crate) proofs: Vec<ProofRecord>,
    pub(crate) diagnostics: Vec<Diagnostic>,
    pub(crate) warnings: Vec<Diagnostic>,
    pub(crate) private_fn_call_bounds:
        BTreeMap<String, (BTreeSet<(u32, usize, usize)>, Vec<Option<(i128, i128)>>)>,
    pub(crate) failed_trait_laws: BTreeSet<(String, String)>,
    pub(crate) trait_law_deps: BTreeMap<(String, String), Vec<(String, String, Span)>>,
    pub(crate) generic_bound_uses: Vec<(String, String, Span)>,
    pub(crate) audit_branch_findings: Vec<crate::spec_audit::SpecAuditFinding>,
    pub(crate) skipped_pkg_ids: BTreeSet<u32>,
    /// Verified `public_interface_digest` for every package (`std/` and user) skipped via
    /// `.tautmeta` / `std_meta.bin`, allowing `compute_fn_env_index_with_opts` to reuse the exact
    /// same single-source `compute_pkg_public_interface_digest` without re-hashing skipped ASTs.
    pub(crate) skipped_pkg_pub_digests: BTreeMap<u32, String>,
    pub(crate) per_pkg_acc: BTreeMap<u32, crate::pkg_meta_plan::PkgProofAcc>,
    pub(crate) meta_replayed_bounds_elided: usize,
    pub(crate) meta_replayed_overflow_free: usize,
    pub(crate) meta_replayed_nonzero_divs: usize,
    pub(crate) meta_replayed_infallible_casts: usize,
    /// Fallback per-`(item_name, ObligationKind)` ordinals for module-level / out-of-fn proofs.
    pub(crate) module_obligation_ordinals: BTreeMap<(String, ObligationKind), u32>,
}

impl ProofAccumState {
    pub(crate) fn take_delta(&mut self, inferred_ensures: &mut Vec<Expr>) -> ItemCheckDelta {
        ItemCheckDelta {
            expected_node_count: 0,
            source_file_id: 0,
            source_item_start: 0,
            source_item_end: 0,
            source_item_line: 0,
            source_item_col: 0,
            file_id_paths: BTreeMap::new(),
            fip_verified_fns: std::mem::take(&mut self.fip_verified_fns),
            arena_verified_fns: std::mem::take(&mut self.arena_verified_fns),
            no_cow_fns: std::mem::take(&mut self.no_cow_fns),
            checkfree_verified_fns: std::mem::take(&mut self.checkfree_verified_fns),
            proved_safe_indices: std::mem::take(&mut self.proved_safe_indices),
            proved_no_overflow: std::mem::take(&mut self.proved_no_overflow),
            proved_nonzero_divs: std::mem::take(&mut self.proved_nonzero_divs),
            farkas_kernel_audited: std::mem::take(&mut self.farkas_kernel_audited),
            kernel_witnesses: std::mem::take(&mut self.kernel_witnesses),
            infallible_casts: std::mem::take(&mut self.infallible_casts),
            refine_cast_types: std::mem::take(&mut self.refine_cast_types),
            hir: std::mem::take(&mut self.hir),
            pending_generic_insts: std::mem::take(&mut self.pending_generic_insts),
            semantic_local_types: std::mem::take(&mut self.semantic_local_types),
            semantic_scopes: std::mem::take(&mut self.semantic_scopes),
            semantic_expr_end_types: std::mem::take(&mut self.semantic_expr_end_types),
            semantic_binding_defs: std::mem::take(&mut self.semantic_binding_defs),
            non_escaping_vars: std::mem::take(&mut self.non_escaping_vars),
            stack_promotable_vars: std::mem::take(&mut self.stack_promotable_vars),
            gpu_graphs: std::mem::take(&mut self.gpu_graphs),
            kernel_dispatch_contracts: std::mem::take(&mut self.kernel_dispatch_contracts),
            bf16_shader_items: std::mem::take(&mut self.bf16_shader_items),
            fn_summaries: std::mem::take(&mut self.fn_summaries),
            inferred_ensures: std::mem::take(inferred_ensures),
            proofs: std::mem::take(&mut self.proofs),
            diagnostics: std::mem::take(&mut self.diagnostics),
            warnings: std::mem::take(&mut self.warnings),
            private_fn_call_bounds: std::mem::take(&mut self.private_fn_call_bounds),
            failed_trait_laws: std::mem::take(&mut self.failed_trait_laws),
            trait_law_deps: std::mem::take(&mut self.trait_law_deps),
            generic_bound_uses: std::mem::take(&mut self.generic_bound_uses),
        }
    }

    pub(crate) fn apply_delta(&mut self, d: ItemCheckDelta) {
        self.fip_verified_fns.extend(d.fip_verified_fns);
        self.arena_verified_fns.extend(d.arena_verified_fns);
        self.no_cow_fns.extend(d.no_cow_fns);
        self.checkfree_verified_fns.extend(d.checkfree_verified_fns);
        self.proved_safe_indices.extend_from(d.proved_safe_indices);
        self.proved_no_overflow.extend_from(d.proved_no_overflow);
        self.proved_nonzero_divs.extend_from(d.proved_nonzero_divs);
        self.farkas_kernel_audited += d.farkas_kernel_audited;
        self.kernel_witnesses.extend(d.kernel_witnesses);
        self.infallible_casts.extend_from(d.infallible_casts);
        self.refine_cast_types.extend(d.refine_cast_types);
        self.hir.extend_from(d.hir);
        self.pending_generic_insts.extend(d.pending_generic_insts);
        self.semantic_local_types.extend(d.semantic_local_types);
        self.semantic_scopes.extend(d.semantic_scopes);
        self.semantic_expr_end_types.extend(d.semantic_expr_end_types);
        self.semantic_binding_defs.extend(d.semantic_binding_defs);
        self.non_escaping_vars.extend(d.non_escaping_vars);
        self.stack_promotable_vars.extend(d.stack_promotable_vars);
        self.gpu_graphs.extend(d.gpu_graphs);
        self.kernel_dispatch_contracts.extend(d.kernel_dispatch_contracts);
        self.bf16_shader_items.extend(d.bf16_shader_items);
        self.fn_summaries.extend(d.fn_summaries);
        self.proofs.extend(d.proofs);
        self.diagnostics.extend(d.diagnostics);
        self.warnings.extend(d.warnings);
        merge_private_fn_call_bounds(&mut self.private_fn_call_bounds, d.private_fn_call_bounds);
        self.failed_trait_laws.extend(d.failed_trait_laws);
        for (k, vs) in d.trait_law_deps {
            self.trait_law_deps.entry(k).or_default().extend(vs);
        }
        self.generic_bound_uses.extend(d.generic_bound_uses);
    }
}

/// Top-level verification context cleanly partitioned into 4 cohesive sub-states:
/// - `defs`: immutable program declarations, methods, traits, and package visibility (`Arc`-shared);
/// - `smt`: SMT translation tables and verifier execution-mode options;
/// - `fn_state`: transient per-function checking, scope, linear/effect, and SSA state;
/// - `acc`: accumulated proof records, diagnostics, HIR, semantic maps, and `.tautmeta` counters.
pub(crate) struct CheckerCtx {
    pub(crate) defs: TypeDefsState,
    pub(crate) smt: SmtConfigState,
    pub(crate) fn_state: FnCheckState,
    pub(crate) acc: ProofAccumState,
}

impl CheckerCtx {
    /// Records a structured `ProofRecord` with explicit 5-class `ObligationKind`, sub-category,
    /// and deterministic canonical identity `(fn_name, kind, ordinal, span_line)` (`Phase 3A.2`).
    pub(crate) fn push_proof(
        &mut self,
        kind: ObligationKind,
        category: ObligationCategory,
        tier: ProofTier,
        span: Span,
        obligation: impl Into<String>,
    ) {
        let (fn_name, ordinal) = if let Some(ref cur) = self.fn_state.cur_fn_name {
            let ctr = self.fn_state.cur_obligation_ordinals.entry(kind).or_insert(0);
            let ord = *ctr;
            *ctr = ctr.saturating_add(1);
            (cur.clone(), ord)
        } else {
            let nm = "<module>".to_string();
            let ctr = self
                .acc
                .module_obligation_ordinals
                .entry((nm.clone(), kind))
                .or_insert(0);
            let ord = *ctr;
            *ctr = ctr.saturating_add(1);
            (nm, ord)
        };
        self.acc.proofs.push(ProofRecord::new(
            obligation, tier, span, kind, category, fn_name, ordinal,
        ));
    }

    /// Records a structured `ProofRecord` attributed to an explicit item/function symbol name.
    pub(crate) fn push_proof_for_fn(
        &mut self,
        fn_name: impl Into<String>,
        kind: ObligationKind,
        category: ObligationCategory,
        tier: ProofTier,
        span: Span,
        obligation: impl Into<String>,
    ) {
        let fn_name = fn_name.into();
        let ordinal = if self.fn_state.cur_fn_name.as_deref() == Some(fn_name.as_str()) {
            let ctr = self.fn_state.cur_obligation_ordinals.entry(kind).or_insert(0);
            let ord = *ctr;
            *ctr = ctr.saturating_add(1);
            ord
        } else {
            let ctr = self
                .acc
                .module_obligation_ordinals
                .entry((fn_name.clone(), kind))
                .or_insert(0);
            let ord = *ctr;
            *ctr = ctr.saturating_add(1);
            ord
        };
        self.acc.proofs.push(ProofRecord::new(
            obligation, tier, span, kind, category, fn_name, ordinal,
        ));
    }
}
