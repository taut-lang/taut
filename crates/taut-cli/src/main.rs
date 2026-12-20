mod cli;
mod doctest;
mod lsp;

pub(crate) use cli::common::{extract_span_snippet, verify_program_cached};
#[cfg(test)]
pub(crate) use cli::common::format_rich_diagnostic_with_src;

use std::env;
use std::process::ExitCode;

fn main() -> ExitCode {
    // Restore default SIGPIPE disposition on Unix so piping `taut check ... | head -n 15`
    // exits cleanly instead of panicking with `failed printing to stdout: Broken pipe (os error 32)`.
    #[cfg(unix)]
    {
        unsafe extern "C" {
            fn signal(sig: i32, handler: usize) -> usize;
        }
        const SIGPIPE: i32 = 13;
        const SIG_DFL: usize = 0;
        unsafe {
            signal(SIGPIPE, SIG_DFL);
        }
    }
    // Windows binaries default to a 1 MiB main-thread stack (vs 8 MiB on Unix), which can
    // overflow under deep recursive AST/MIR passes in debug builds; run on a 16 MiB stack.
    #[cfg(windows)]
    {
        return std::thread::Builder::new()
            .name("taut-main".into())
            .stack_size(16 * 1024 * 1024)
            .spawn(run_main)
            .expect("spawn taut-main thread")
            .join()
            .unwrap_or_else(|_| ExitCode::FAILURE);
    }
    #[cfg(not(windows))]
    {
        run_main()
    }
}

fn run_main() -> ExitCode {
    taut_lower::gpu_bridge::register_pure_tool_builder(cli::pure_tools::ensure_pure_tool_bin);
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        print_usage();
        return ExitCode::from(2);
    }

    let subcmd = args[1].as_str();
    let sub_args = &args[2..];

    if subcmd == "help" {
        if let Some(target) = sub_args.first() {
            if let Some(h) = subcommand_help(target.as_str()) {
                println!("{}", h);
                return ExitCode::SUCCESS;
            }
            eprintln!("unknown subcommand `{}`", target);
            print_usage();
            return ExitCode::from(2);
        }
        print_usage();
        return ExitCode::SUCCESS;
    }

    // Universal `-h` / `--help` on every CLI subcommand (exits 0 with focused subcommand usage).
    // For `run`, only intercept `-h`/`--help` before the target `.taut` path so `taut run app.taut --help`
    // still forwards `--help` to the user program's `os.args()`.
    let wants_sub_help = if subcmd == "run" {
        sub_args
            .first()
            .is_some_and(|a| a == "-h" || a == "--help")
    } else {
        has_help_flag(sub_args)
    };
    if wants_sub_help {
        if let Some(h) = subcommand_help(subcmd) {
            println!("{}", h);
            return ExitCode::SUCCESS;
        }
    }

    if let Some(code) = cli::api::maybe_reexec_toolchain(&args) {
        return code;
    }

    let exit_code = match subcmd {
        "api" => cli::api::cmd_api(sub_args),
        "toolchain" => cli::api::cmd_toolchain(sub_args),
        "check" => cli::check::cmd_check(sub_args),
        "run" => cli::run_test::cmd_run(sub_args),
        "test" => cli::run_test::cmd_test(sub_args),
        "coverage" => cli::coverage::cmd_coverage(sub_args),
        "evolve" => cli::check::cmd_evolve(sub_args),
        "modelcheck" => cli::check::cmd_modelcheck(sub_args),
        "build" => cli::build::cmd_build_aot(sub_args),
        "targets" => cli::build::cmd_targets(sub_args),
        "build-wasm" => cli::build::cmd_build_wasm(sub_args),
        "verify-proofs" => cli::check::cmd_verify_proofs(sub_args),
        "lean" => cli::lean_sync::cmd_lean(sub_args),
        "prove" => cli::prove_lean::cmd_prove(sub_args),
        "receipt" => cli::receipt::cmd_receipt(sub_args),
        "skill" => cli::skill::cmd_skill(sub_args),
        "audit-completeness" => cli::check::cmd_audit_completeness(sub_args),
        "pkg" => cli::pkg::cmd_pkg(sub_args),
        "cache" => cli::pkg::cmd_cache(sub_args),
        "new" => cli::tools::cmd_new(sub_args),
        "doc" => cli::doc::cmd_doc(sub_args),
        "doctest" => doctest::cmd_doctest(sub_args),
        "bench" => cli::run_test::cmd_bench(sub_args),
        "llm" => {
            eprintln!(
                "error: `taut llm` (legacy Rust `taut-llm` companion binary) has been retired per D-74.\n\
                 Use the Pure-Taut AI stack in `packages/taut-ai` instead:\n  \
                   taut run examples/showcase/taut_llm_cli.taut -- <model.gguf> --prompt \"...\"\n  \
                   taut run examples/showcase/taut_llm_server.taut -- <model.gguf> --port 8080"
            );
            ExitCode::from(2)
        }
        "fmt" => cli::tools::cmd_fmt(sub_args),
        "bindgen" => cli::bindgen::cmd_bindgen(sub_args),
        "lsp" => lsp::run_lsp_stdio(),
        "-h" | "--help" => {
            print_usage();
            ExitCode::SUCCESS
        }
        "-V" | "--version" | "version" => {
            println!("taut {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        other => {
            eprintln!("unknown subcommand `{}`", other);
            print_usage();
            ExitCode::from(2)
        }
    };
    taut_verify::shutdown_resident_lean_workers();
    exit_code
}

fn has_help_flag(args: &[String]) -> bool {
    for a in args {
        if a == "--" {
            break;
        }
        if a == "-h" || a == "--help" {
            return true;
        }
    }
    false
}

fn subcommand_help(subcmd: &str) -> Option<&'static str> {
    match subcmd {
        "api" => Some(
            "taut api — Dump & verify frozen standard-library API & Liskov formal contracts (D-70 / D-75)\n\n\
             USAGE:\n  \
               taut api dump     [--std-dir <path>] [--out <path>] [--pkg <prefix>]\n  \
               taut api generate [--std-dir <path>] [--out <path>] [--pkg <prefix>]\n  \
               taut api check    [--api-dir <path>] [--std-dir <path>] [--pkg <prefix>] [--require-next] [--json]\n  \
               taut api diff     [--api-dir <path>] [--std-dir <path>] [--pkg <prefix>] [--json]\n  \
               taut api next     [--api-dir <path>] [--std-dir <path>] [--pkg <prefix>] [--tag <id>]\n  \
               taut api --self-test\n\n\
             OPTIONS:\n  \
               --std-dir <path>            Override `std/` directory root\n  \
               --api-dir <path>            Override `api/` baseline directory root\n  \
               --out <path>                Write canonical sorted API spec to `<path>`\n  \
               --pkg <prefix>              Filter extraction/check to packages matching `<prefix>`\n  \
               --tag <id>                  Proposal/decision tag for `taut api next` (default `D-70`)\n  \
               --require-next              Fail closed on any new public API not staged in `api/next/*.txt` with `#<id>`\n  \
               --no-smt                    Accepted for compatibility (Pure-Taut Liskov checker runs deterministically in-process)\n  \
               --json                      Emit structured JSON compatibility/diff report\n  \
               -h, --help                  Print this help message",
        ),
        "toolchain" => Some(
            "taut toolchain — Inspect bundled `~/.taut/toolchains/` installations & active compatibility mode (D-70)\n\n\
             USAGE:\n  \
               taut toolchain list [--json]\n  \
               taut toolchain current [--json]\n  \
               taut toolchain path [<version>]\n\n\
             ENVIRONMENT:\n  \
               TAUT_TOOLCHAIN              `local` (default), `auto`, or pinned tag like `taut0.7.2`\n  \
               TAUT_TOOLCHAINS_DIR         Override `~/.taut/toolchains/` root directory\n  \
               -h, --help                  Print this help message",
        ),
        "check" => Some(
            "taut check — Run L0 + L1 (Z3) Fail-Closed verification & Protocol Solver\n\n\
             USAGE:\n  \
               taut check <file.taut|pkg_dir>... [OPTIONS]\n  \
               taut check --workspace [dir] [OPTIONS]\n\n\
             OPTIONS:\n  \
               --workspace                 Verify all members declared in workspace `taut.toml`\n  \
               --verbose-std               List individual `std/` proof lines & functions (folded by default)\n  \
               --profile-proofs            Show per-function L0/L1 proof and optimization breakdown\n  \
               --profile-compile           Show compiler phase timing breakdown (load/parse/verify/total)\n  \
               --prewarm-std-cache <dir>   Verify all `std/` packages and emit compact binary `std_meta.bin` bundle to `<dir>`\n  \
               --paranoid                  Dual-kernel cross-check: re-audit all kernel witnesses with Pure-Taut `packages/taut-kernel`\n  \
               --report-traps              Report residual (uneliminated) runtime trap check sites\n  \
               --trust-report              Emit 3D Trust-Cone Health Receipt (trap density, TCB surface, D-53 proof engine)\n  \
               --trust-report-json <file>  Write 3D Trust-Cone Health Receipt JSON to `<file>`\n  \
               --spec-mutate               Run S1 anti-vacuity mutation testing on `ensures`-bearing functions\n  \
               --spec-mutate-min-score <N> Fail closed if `--spec-mutate` kill score is below `<N>%`\n  \
               --audit-specs               Run Phase 3B.1 spec sufficiency auditor (unsat requires, unrealizable ensures, unique_result, redundant clauses, unreachable branches)\n  \
               --require-unique-or-spec    With `--audit-specs`, run Z3 uniqueness pre-gate on every pure non-test fn with `ensures` lacking `@verify.unique_result`\n  \
               --probe-degenerate          With `--audit-specs`, opt-in degenerate-implementation probe (`id`, `swap`, `const`, `proj`, `empty_seq`) with distinguishing witness\n  \
               --audit-optimality          Run read-only Phase 4.1 5-state optimality audit (clamped L <= OPT <= U <= C0, spec pre-gate, zero codegen rewrites)\n  \
               --opt-out <file>            Write read-only optimality audit JSON section to `<file>` (implies `--audit-optimality`)\n  \
               --strict                    With `--audit-specs`, fail closed (exit 1) if any spec-sufficiency issue or `unknown` is reported\n  \
               --autoharness               Synthesize S5 symbolic checkfree harnesses for all `pub fn`s\n  \
               --warn-redundant-checks     Emit W0451 warnings for checks already implied by `type`/`alias` `where` invariants\n  \
               --json                      Emit full verification report as JSON\n  \
               --format <text|json|sarif>  Select diagnostic output format\n  \
               --emit-proofs <dir>         Export SMT-LIB2 + minimal-TCB kernel proof bundle\n  \
               --emit-artifacts <dir>      Write `comptime_emit_artifact` outputs safely to `<dir>`\n  \
               --export-lean4 <dir>        Export Lean 4 theorem obligations\n  \
               --emit-repro-test <file>    Emit counterexample regression test on failure\n  \
               --receipt-out <file>        Emit SHA-256-sealed Verification Receipt (spec cone hash, assumptions & layer coverage)\n  \
               --strict-coverage           Fail closed (exit 1) if any requested verification/export layer is NO_OBLIGATIONS, UNCOVERED, BUDGET_EXHAUSTED, or FAILED\n  \
               --require-endpoint <ep>     Fail closed if highest covered proof endpoint < `<ep>` (`hir|mir|kir|object|linked_image|process`)\n  \
               --mir-verify                Run hybrid MIR CFG verifier alongside AST verifier\n  \
               --strict-wired              Fail closed on unwired `@verify.lean` functions with 0 runtime call sites (D-67)\n  \
               --formal-coverage           Compute orthogonal formal verification coverage (D-53 strict per-layer)\n  \
               --formal-coverage-format    Select formal coverage format (`summary|json|markdown`)\n  \
               --formal-coverage-out <f>   Write formal coverage report to file `<f>`\n  \
               --max-unknown <N>           Fail closed if undetermined (`unknown`) obligations exceed `<N>`\n  \
               --fail-on-unproved-unsafe   Fail closed if any function contains unproved `unsafe`\n  \
               -h, --help                  Print this help message",
        ),
        "build" => Some(
            "taut build — Verify (Fail-Closed) & AOT-compile to native/cross/embedded/Wasm/polyglot artifacts\n\n\
             USAGE:\n  \
               taut build <file.taut|pkg_dir> [-o <out>] [OPTIONS]\n\n\
             OPTIONS:\n  \
               -o <path>                   Output binary, library, object, or `.wasm` path\n  \
               --backend <auto|kova|llvm>  Codegen backend (`auto` = Kova-first default; `kova` strict; `llvm` escape hatch)\n  \
               --opt <O0|O1|O2|O3|Os|Oz>   Optimization level (default: O3)\n  \
               --lib <static|shared|obj>   Build a C-ABI library (`--lib shared` hides internal runtime symbols)\n  \
               --soname / --install-name   Set shared-library SONAME (Linux) / install_name (macOS, e.g. `@rpath/libfoo.dylib`)\n  \
               --no-runtime                With `--lib static`, omit bundling `taut_rt` for multi-lib co-linking\n  \
               --target <name|triple|json> Cross-compilation target (see `taut targets`)\n  \
               --sysroot <dir>             Cross-compilation sysroot directory\n  \
               --linker <ld>               Override linker (`-fuse-ld=<ld>`)\n  \
               --size / --strip            Minimize binary size (`-Oz` + section GC) / strip symbols\n  \
               --report-size               Print output artifact size breakdown\n  \
               --profile-compile           Show compiler phase timing breakdown (load/verify/MIR/LLVM/clang)\n  \
               --checked-overflow          Trap on unproved signed integer overflow (default)\n  \
               --unchecked-overflow        Disable checked-overflow traps\n  \
               --validate-lowering         Run MIR -> LLVM/Kova KIR QF_BV translation validation\n  \
               --receipt-out <file>        Emit SHA-256-sealed Verification Receipt (including lowering TV layer coverage)\n  \
               --strict-coverage           Fail closed (exit 1) if any verification/TV layer is NO_OBLIGATIONS, UNCOVERED, BUDGET_EXHAUSTED, or FAILED\n  \
               --require-endpoint <ep>     Fail closed if highest covered proof endpoint < `<ep>` (`hir|mir|kir|object|linked_image|process`)\n  \
               --emit-llvm <file.ll>       Save emitted LLVM IR\n  \
               --emit-kir <file.kir>       Save emitted Kova KIR v0.1 IR\n  \
               --emit-artifacts <dir>      Write `comptime_emit_artifact` outputs safely to `<dir>`\n  \
               --emit-header <file.h>      Emit C99 header for `@ffi.export` symbols\n  \
               --export <lang|all>         Generate polyglot bindings (python,node,swift,java,kotlin,cpp,rust,zig,go)\n  \
               --export-dir <dir>          Output directory for `--export`\n  \
               -g, --debug                 Emit DWARF debug info\n  \
               -l <lib> / -L <dir>         Link extra native library / library search directory\n  \
               --c-src <file.c>            Compile and link companion C/ObjC source file\n  \
               -h, --help                  Print this help message",
        ),
        "run" => Some(
            "taut run — Verify and execute `main()` via JIT, cached AOT, MIR, or Kova\n\n\
             USAGE:\n  \
               taut run [--backend auto|jit|aot|mir|kova] <file.taut|pkg_dir> [-- <program-args...>]\n\n\
             OPTIONS:\n  \
               --backend <auto|jit|aot|mir|kova>  Execution backend (default: auto)\n  \
               -h, --help                         Print this help message",
        ),
        "test" => Some(
            "taut test — Verify and execute `@test fn` suites with Perceus zero-leak checks\n\n\
             USAGE:\n  \
               taut test [file.taut|pkg_dir]... [OPTIONS]\n  \
               taut test --workspace [dir] [OPTIONS]\n\n\
             OPTIONS:\n  \
               --backend <auto|jit|aot|mir|kova>  Execution backend (default: auto)\n  \
               --workspace                   Run tests across all workspace members (or all packages under root `taut.toml`)\n  \
               --filter <substr>             Run only tests whose name contains `<substr>`\n  \
               --exact                       Match `--filter` against the full test function name\n  \
               -r, --recursive               Discover and run tests recursively\n  \
               --no-leak-check               Skip per-test Perceus `live_objects == 0` assertion\n  \
               --coverage                    Collect backend-agnostic dynamic test coverage (`mir|jit|aot|kova`)\n  \
               --coverage-format <fmt>       Output format (`summary|json|lcov|html`)\n  \
               --coverage-out <path>         Write formatted coverage output to `<path>`\n  \
               --lcov-out <path>             Write Codecov-compatible pure dynamic LCOV to `<path>`\n  \
               --min-line <pct>              Fail closed (exit 1) if line coverage < `<pct>`\n  \
               --min-branch <pct>            Fail closed (exit 1) if branch coverage < `<pct>`\n  \
               -h, --help                    Print this help message",
        ),
        "coverage" => Some(
            "taut coverage — Unified 4-Layer Test Coverage + Orthogonal Formal Verification Coverage (D-53)\n\n\
             USAGE:\n  \
               taut coverage [file.taut|pkg_dir]... [OPTIONS]\n  \
               taut coverage --workspace [dir] [OPTIONS]\n\n\
             OPTIONS:\n  \
               --backend <auto|jit|aot|mir|kova>  Execution backend (default: auto)\n  \
               --workspace                        Cover all workspace members\n  \
               -r, --recursive                    Discover packages recursively\n  \
               --diff-base <git-ref>              Slice patch coverage, unknown delta & P0 blind spots vs `<git-ref>`\n  \
               --lcov-out <path>                  Emit pure dynamic LCOV for Codecov\n  \
               --sarif-out <path>                 Emit SARIF v2.1.0 for GitHub Code Scanning / PR annotations\n  \
               --md-out <path>                    Emit compact GitHub Actions Markdown with 4-quadrant risk matrix\n  \
               --html-out <path>                  Emit self-contained zero-CDN dual-gutter HTML report\n  \
               --json-out <path>                  Emit unified D-53 non-conflating JSON report\n  \
               --badge-out <path>                 Emit Shields.io Endpoint JSON for `Formal Safety` badge\n  \
               --min-line <pct>                   Fail closed if dynamic line coverage < `<pct>`\n  \
               --min-branch <pct>                 Fail closed if dynamic branch coverage < `<pct>`\n  \
               --min-patch-line <pct>             Fail closed if `--diff-base` patch line coverage < `<pct>`\n  \
               --max-unknown <N>                  Fail closed if `unknown` formal obligations > `<N>`\n  \
               --fail-on-untested-unsafe          Fail closed if any `unsafe`/FFI trust boundary has 0 test hits\n  \
               --fail-on-unproved-unsafe          Fail closed if any function contains unproved `unsafe`\n  \
               -h, --help                         Print this help message",
        ),
        "fmt" => Some(
            "taut fmt — Format Taut source files or directories with canonical indentation\n\n\
             USAGE:\n  \
               taut fmt <file-or-dir>... [--check]\n\n\
             OPTIONS:\n  \
               --check                     Verify formatting without modifying files (exit 1 on diff)\n  \
               -h, --help                  Print this help message",
        ),
        "audit-completeness" => Some(
            "taut audit-completeness — Exhaustive AST×layer & Scalar×Op completeness scorecard\n\n\
             USAGE:\n  \
               taut audit-completeness [--json] [--write-doc <md>] [--check-doc <md>] [--deep [--seed <u64>] [--cases <N>]]\n\n\
             OPTIONS:\n  \
               --json                      Emit scorecard as JSON\n  \
               --write-doc <md>            Write generated matrix markdown to `<md>`\n  \
               --check-doc <md>            Fail if `<md>` is out of sync with live compiler matrix\n  \
               --deep                      Run seeded differential fuzz/parity suite\n  \
               -h, --help                  Print this help message",
        ),
        "verify-proofs" => Some(
            "taut verify-proofs — Independently audit exported proof certificates & @verify.lean source pins\n\n\
             USAGE:\n  \
               taut verify-proofs [<dir>] [--solver kernel|dep-kernel|taut-lean|lean4|lean4-kernel|z3|cvc5|all|auto] [--cross-check-lean] [--pins <verify/pins.txt>] [--scan <path>] [--update-pins] [--lean <file.lean>] [--report-json <out.json>]\n\n\
             OPTIONS:\n  \
               --solver <kind>             Audit backend (`taut-lean` native Pure-Taut kernel, `lean4`, `lean4-kernel`, `kernel`, `dep-kernel`, `z3`, `cvc5`, `all`, or `auto`)\n  \
               --cross-check-lean          Dual-oracle mode: run BOTH `taut-lean` AND official `lean` kernel and require parity\n  \
               --pins <file>               Verify Marmot-style canonical token-hash pins manifest\n  \
               --root <dir>                Root directory for resolving relative pin/Lean paths\n  \
               --scan <path>               Scan .taut files/dirs for `@verify.lean(...)` pin attributes\n  \
               --update-pins               Recompute and write canonical token-hash pins manifest\n  \
               --strict-wired              Fail closed on unwired `@verify.lean` functions with 0 runtime call sites (D-67)\n  \
               --require-lean-kernel       Fail closed if Lean 4 kernel is unavailable\n  \
               --no-lean-worker            Run fresh one-shot `lean` subprocesses instead of resident worker (CI cross-check)\n  \
               --lean <file.lean>          Audit standalone Lean 4 proof file (`0 sorry`, `#print axioms`)\n  \
               --report-json <path>        Emit strict D-53 non-conflating verification receipt JSON\n  \
               -h, --help                  Print this help message",
        ),
        "lean" => Some(
            "taut lean — Seamless bidirectional Lean 4 workspace sync, kernel audit & receipt sealing\n\n\
             USAGE:\n  \
               taut lean sync   [file.taut|pkg_dir]... [--dir proofs/lean4] [--engine auto|taut-lean|lean4|both] [--workspace] [--check] [--fn <name>]\n  \
               taut lean status [file.taut|pkg_dir]... [--workspace]\n\n\
             OPTIONS:\n  \
               --dir <dir>                 Lean 4 workspace directory (default: `proofs/lean4`)\n  \
               --engine <mode>             Verification engine: `auto` (default: fast `taut-lean` with official `lean` fallback), `taut-lean` (strict fail-closed), `lean4` (official Lean 4), or `both` (dual-oracle parity)\n  \
               --workspace                 Discover targets across all workspace members\n  \
               --check                     Fail closed without modifying files or scaffolding stubs (CI mode)\n  \
               --fn <name>                 Filter to a specific `@verify.lean` function\n  \
               -h, --help                  Print this help message",
        ),
        "prove" => Some(
            "taut prove — Scaffold & incrementally verify `@verify.lean(...)` proofs with Lean 4\n\n\
             USAGE:\n  \
               taut prove --lean [file.taut|pkg_dir]... [--fn <name>]\n  \
               taut prove --lean --workspace [dir] [--fn <name>]\n\n\
             OPTIONS:\n  \
               --lean                      Use the Lean 4 kernel bridge (default)\n  \
               --workspace                 Discover and prove `@verify.lean` targets across all workspace members\n  \
               --fn <name>                 Filter to a specific `@verify.lean` function name\n  \
               -h, --help                  Print this help message",
        ),
        "receipt" => Some(
            "taut receipt — Inspect & diff SHA-256-sealed Verification Receipts (Bounded Two-Surface Review)\n\n\
             USAGE:\n  \
               taut receipt inspect <receipt.json> [--verify] [--json]\n  \
               taut receipt verify <receipt.json> [--require-covered] [--require-endpoint <ep>] [--approved-axioms <a,b,c>] [--json]\n  \
               taut receipt diff <old.json> <new.json> [--json] [--fail-on-spec-or-assumption-change]\n\n\
             OPTIONS:\n  \
               --verify                            Verify SHA-256 seal & internal consistency fail-closed\n  \
               --require-covered                   Fail closed (exit 1) if any layer is NO_OBLIGATIONS, UNCOVERED, BUDGET_EXHAUSTED, or FAILED\n  \
               --require-endpoint <ep>             Fail closed if highest covered endpoint < `<ep>` (`hir|mir|kir|object|linked_image|process`)\n  \
               --approved-axioms <a,b,c>           Override allowed transitive Lean axioms (default: `propext,Classical.choice,Quot.sound`)\n  \
               --fail-on-spec-or-assumption-change Exit 1 if any spec cone or assumption changed\n  \
               --json                              Emit structured JSON output\n  \
               -h, --help                          Print this help message",
        ),
        "skill" => Some(
            "taut skill — Print built-in authoritative Taut Agent Skills (`SKILL.md`)\n\n\
             USAGE:\n  \
               taut skill [list]\n  \
               taut skill show <name>\n\n\
             SKILLS:\n  \
               taut-core, taut-vericoding, taut-metaprogramming, taut-boundary-audit",
        ),
        "modelcheck" => Some(
            "taut modelcheck — Run L2-b protocol safety/liveness checker & TLA+/Quint exporter\n\n\
             USAGE:\n  \
               taut modelcheck [file.taut|pkg_dir]... [--workspace] [--backend rust] [--export-tla <dir>] [--export-quint <dir>] [--replay <trace.jsonl>] [--json]",
        ),
        "evolve" => Some(
            "taut evolve — Verify schema evolution compatibility & generate Expand-Contract SQL\n\n\
             USAGE:\n  \
               taut evolve check <v1.taut> <v2.taut> [--lock <file>] [--emit-migration <sql>] [--json]",
        ),
        "pkg" => Some(
            "taut pkg — Manage `taut.toml`, `taut.lock` SHA-256 ledger, git/registry deps & publishing\n\n\
             USAGE:\n  \
               taut pkg <init|lock|verify|tree|add|sync|publish|search> [args...]",
        ),
        "cache" => Some(
            "taut cache — Inspect, warm, or prune the global build/verify/SMT disk cache\n\n\
             USAGE:\n  \
               taut cache <dir|status|gc|clean|warmup-std> [OPTIONS]\n\n\
             OPTIONS:\n  \
               warmup-std [mod...] [--filter <name>] [--verbose]  Pre-warm cross-program `std/` proof cache\n  \
               gc [--max-mb N] [--keep-versions K] [--max-age-days D]\n  \
               --dir <path>                                       Override cache root directory\n  \
               -h, --help                                         Print this help message",
        ),
        "new" => Some(
            "taut new — Scaffold a new verified Taut project\n\n\
             USAGE:\n  \
               taut new <name> [--template cli|lib|web|gpui|game|openui-web|tui|gpu]",
        ),
        "doc" => Some(
            "taut doc — Generate Markdown & HTML API reference from verified AST\n\n\
             USAGE:\n  \
               taut doc <file_or_dir> [-o <dir>] [--format md|html|both]",
        ),
        "doctest" => Some(
            "taut doctest — Extract, verify, and run Taut code blocks in Markdown & HTML docs\n\n\
             USAGE:\n  \
               taut doctest <file_or_dir>... [--check-only] [--verbose]",
        ),
        "bench" => Some(
            "taut bench — Compile with LLVM -O3 and run timed benchmark iterations\n\n\
             USAGE:\n  \
               taut bench <file.taut> [--iters <N>]",
        ),
        "bindgen" => Some(
            "taut bindgen — Generate verified Taut FFI bindings from C headers via Clang AST\n\n\
             USAGE:\n  \
               taut bindgen <header.h> [-o <out.taut>] [-I <dir>] [-D <MACRO>] [--lib <name>]",
        ),
        "targets" => Some(
            "taut targets — List built-in cross-compilation targets (OS/arch/mobile/Wasm/embedded MCUs)\n\n\
             USAGE:\n  \
               taut targets",
        ),
        "build-wasm" => Some(
            "taut build-wasm — Compile declarative `.taut` view/pacing module to WebAssembly store\n\n\
             USAGE:\n  \
               taut build-wasm <app.taut> [-o <out.wasm>]",
        ),
        "lsp" => Some(
            "taut lsp — Run Language Server Protocol (JSON-RPC 2.0 over stdio)\n\n\
             USAGE:\n  \
               taut lsp",
        ),
        _ => None,
    }
}

fn print_usage() {
    println!(
        r#"taut — Verified Systems, Web & Distributed Application Language

USAGE:
  taut check <file.taut>... [--mir-verify] [--report-traps] [--trust-report] [--spec-mutate] [--autoharness] [--warn-redundant-checks] [--json] [--profile-proofs] [--profile-compile] [--verbose-std] [--emit-proofs <dir>] [--export-lean4 <dir>] [--emit-repro-test <out.taut>] [--receipt-out <receipt.json>]
                                                  Run L0 + L1 (Z3/cvc5) Fail-Closed verification, MIR verifier, Lean 4 export & Receipts
  taut verify-proofs <dir|target> [--solver kernel|dep-kernel|taut-lean|lean4|lean4-kernel|z3|cvc5|all|auto] [--cross-check-lean]
                                                  Independently audit exported SMT-LIB2, kernel, `taut-lean`, or Lean 4 proof certificates
  taut lean <sync|status> [file|pkg_dir]... [--dir proofs/lean4] [--engine auto|taut-lean|lean4|both] [--workspace] [--check]
                                                  Sync `proofs/lean4/TautSpecDefs.lean`, audit proofs via `taut-lean`/Lean 4 & seal `.taut/lean4_receipt.json`
  taut prove --lean [file|pkg_dir]... [--workspace] [--fn <name>]
                                                  Scaffold `.taut/lean/*/TautSpec.lean` & incrementally prove `@verify.lean` obligations
  taut receipt <inspect|verify|diff> ... [--fail-on-spec-or-assumption-change] [--json]
                                                  Verify SHA-256 receipt integrity & run two-surface bounded-review diffs
  taut skill [list|show <name>]                   Print built-in authoritative Taut Agent Skills (`SKILL.md`)
  taut audit-completeness [--json] [--write-doc <md>] [--check-doc <md>] [--deep [--seed <u64>] [--cases <N>]]
                                                  Print exhaustive enum×layer & Scalar×Op capability completeness scorecard
  taut run [--backend auto|jit|aot|mir|kova] <file.taut|pkg_dir> [-- <program-args...>]
                                                  Verify and execute `main()` via JIT, cached AOT, pure MIR, or Kova MAP_JIT
  taut test [file.taut|pkg_dir] [--backend auto|jit|aot|mir|kova] [--filter <substr>] [-r|--recursive] [--no-leak-check] [--coverage] [--lcov-out <f>] [--min-line <p>] [--min-branch <p>]
                                                  Verify and run `@test fn` tests with per-test Perceus zero-leak checks & dynamic coverage
  taut coverage [file.taut|pkg_dir] [--backend auto|jit|aot|mir|kova] [--diff-base <ref>] [--lcov-out <f>] [--sarif-out <f>] [--md-out <f>] [--html-out <f>] [--json-out <f>] [--badge-out <f>]
                                                  Run unified dynamic test + D-53 orthogonal formal verification coverage & 4-quadrant risk matrix
  taut build <file.taut> -o <out> [--backend auto|llvm|kova] [--opt O0|O2|O3] [--target <name|triple|json>] [--lib static|shared|obj] [--no-runtime] [--profile-compile]
        [--sysroot <dir>] [--linker <ld>] [--checked-overflow] [--validate-lowering] [--emit-header <h>] [--emit-llvm <ll>] [--emit-kir <kir>]
        [--export python|node|swift|java|kotlin|cpp|rust|zig|go|all] [--export-dir <dir>]
        [--emit-python <dir>] [--emit-napi <dir>] [--emit-cpp <hpp>] [--emit-jni <c>] [--emit-java <java>]
        [--emit-swift <sw>] [--emit-kotlin <kt>] [--emit-rust <rs>] [--emit-zig <zig>] [--emit-go <go>]
        [-g|--debug] [-l <lib>] [-L <dir>] [--c-src <c>]
                                                  Verify (Fail-Closed) & AOT-compile to native/cross/embedded/Wasm/polyglot libs
  taut targets                                   List built-in cross-compilation targets (OS/arch/mobile/Wasm/embedded MCUs)
  taut bindgen <header.h> [-o <out.taut>] [-I <dir>] [-D <MACRO>] [--lib <name>]
                                                  Generate verified Taut FFI bindings via Clang AST JSON
  taut build-wasm <app.taut> [-o <out.wasm>]       Compile declarative .taut view/pacing to binary WebAssembly store
  taut evolve check <v1.taut> <v2.taut> [--lock <file>] [--emit-migration <sql>] [--json]
                                                  Verify schema evolution compatibility, ledger & Expand-Contract SQL
  taut modelcheck [file.taut|pkg_dir]... [--workspace] [--export-tla <dir>] [--export-quint <dir>] [--backend rust] [--replay <trace.jsonl>] [--json]
                                                  Run L2-b protocol safety/liveness model checker, TLA+/Quint export & trace replay
  taut api <dump|check> [--api-dir <dir>] [--std-dir <dir>] [--out <file>] [--require-next] [--json]
                                                  Dump & verify frozen `std/` API + Liskov formal contracts against `api/`
  taut toolchain <list|current|path> [<ver>] [--json]
                                                  Inspect bundled `~/.taut/toolchains/` installations & active compatibility mode
  taut pkg <init|lock|verify|tree|add|sync|publish|search> [dir]
                                                  Manage `taut.toml`, `taut.lock` SHA-256 ledger, git deps & local registry
  taut cache <dir|status|gc|clean|warmup-std> [--max-mb N] [--keep-versions K] [--max-age-days D]
                                                  Inspect, warm `std/` proofs, or prune the shared global build/verify/SMT cache (auto async GC)
  taut new <name> [--template cli|lib|web|gpui|game|openui-web|tui|gpu]
                                                  Scaffold a new verified Taut project with tests & manifest
  taut doc <file_or_dir> [-o <dir>] [--format md|html|both]
                                                  Generate Markdown & HTML API reference from verified AST
  taut doctest <file_or_dir>... [--check-only] [--verbose]
                                                  Extract & verify (and run) Taut code blocks in Markdown & HTML docs
  taut bench <file.taut> [--iters <N>]             Compile with LLVM -O3 and run timed benchmark iterations
  taut fmt <file-or-dir>... [--check]              Format Taut source files/dirs with canonical indentation
  taut lsp                                       Run Language Server Protocol (JSON-RPC 2.0 over stdio)"#
    );
}

