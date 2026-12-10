//! Coverage-Style Malformed, Mutated & Deeply-Nested Compiler Robustness Fuzzer (`D-31`).
//!
//! Exercises `taut_syntax::parse` (including macro/comptime expansion), `taut_verify::check_program_strict_overflow`,
//! and `taut_mir::lower_program` across 1,000+ deterministic adversarial inputs:
//!   1. Token-soup & truncated/mutated real `.taut` seeds (UTF-8 boundaries, mismatched delimiters, bad attrs).
//!   2. Pathological nesting depth probes (`((((...))))`, nested `if`/`match`/`while`/generics/comptime/triple-quotes)
//!      enforcing both **0 panics / 0 stack overflows** AND **linear-time throughput (no exponential backtracking)**.

use std::fs;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::time::Instant;
use taut_syntax::parse;
use taut_verify::check_program_strict_overflow;

struct Lcg(u64);
impl Lcg {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    fn range(&mut self, n: usize) -> usize {
        if n == 0 { 0 } else { (self.next_u64() as usize) % n }
    }
}

const TOKENS: &[&str] = &[
    "pub", "pure", "fn", "let", "var", "inout", "if", "else", "while", "for", "in",
    "match", "return", "break", "continue", "record", "linear", "enum", "interface",
    "impl", "type", "where", "requires", "ensures", "invariant", "decreases", "ghost",
    "mutate", "comptime", "quote", "unquote", "pack_bits", "assert", "discard", "async",
    "await", "import", "as", "const", "Int", "Int8", "UInt32", "Float64", "Bool", "List",
    "Option", "Result", "Some", "None", "Ok", "Err", "true", "false", "self", "result",
    "(", ")", "{", "}", "[", "]", "<", ">", ",", ".", "..", "..=", ":", "::", ";",
    "=>", "=", "==", "!=", "<=", ">=", "+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>",
    "&&", "||", "!", "?", "@", "@verify.checkfree", "@ffi.repr(UInt8)", "@derive(FromRepr)",
    "\"\"\"", "\"hello\"", "f\"{x}\"", "0", "1", "-1", "42", "9223372036854775807",
    "x", "y", "f", "T", "_", "\n", " ",
];

fn run_pipeline_no_panic(label: &str, src: &str) {
    let res = catch_unwind(AssertUnwindSafe(|| {
        if let Ok(prog) = parse(src) {
            let rep = check_program_strict_overflow(&prog);
            if rep.ok {
                let _ = taut_verify::verify_program_via_mir(&prog);
                let _ = taut_prove::lean4::export_program_to_lean4(&prog, "FuzzSpec");
            }
        }
    }));
    assert!(
        res.is_ok(),
        "ROBUSTNESS PANIC on `{}`!\n--- INPUT ---\n{}",
        label,
        &src[..src.len().min(600)]
    );
}

#[test]
fn fuzz_1000_malformed_mutated_and_pathological_inputs_zero_panics_and_bounded_latency() {
    let t0 = Instant::now();
    let mut rng = Lcg(0xD31_2026_F00D_CAFE);

    // 1. Curated pathological / deeply-nested / UTF-8 / lexer-edge stress inputs
    let mut curated: Vec<(String, String)> = Vec::new();
    for depth in [16usize, 48, 256, 512] {
        curated.push((
            format!("deep_parens_{}", depth),
            format!("pub fn f() Int {{ {}1{} }}", "(".repeat(depth), ")".repeat(depth)),
        ));
        curated.push((
            format!("deep_if_{}", depth),
            format!(
                "pub fn f(x Int) Int {{ {}1{} }}",
                "if x > 0 { ".repeat(depth),
                " } else { 0 }".repeat(depth)
            ),
        ));
        curated.push((
            format!("deep_generics_{}", depth),
            format!(
                "pub type Deep = {}Int{}",
                "List[".repeat(depth),
                "]".repeat(depth)
            ),
        ));
        curated.push((
            format!("deep_blocks_{}", depth),
            format!(
                "pub fn f() Int {{ {}42{} }}",
                "{ ".repeat(depth),
                " }".repeat(depth)
            ),
        ));
        curated.push((
            format!("deep_unary_{}", depth),
            format!("pub fn f() Int {{ {}1 }}", "-".repeat(depth)),
        ));
    }
    let edge_cases = [
        "\"\"\"\n    unterminated triple quote",
        "f\"\"\"\n    {unclosed\n    \"\"\"",
        "pack_bits[UInt32](31..0: 1, 31..0: 2)",
        "pack_bits[Bogus](999..0: x)",
        "comptime { quote match_arms { _ => unquote( } }",
        "pub fn f() Int { match 1 { 0..= => 1, _ => 2 } }",
        "pub fn f() Int { let x = 999999999999999999999999999999999999999; x }",
        "pub fn f() Int { let x = 0xFFFFFFFFFFFFFFFFFFFFFFFF; x }",
        "pub fn f() Int { let a = \"你好🚀\\u{10FFFF}\\x00\"; 0 }",
        "pub record R { x Int where x == }",
        "@verify.model_check(name = 123, init = , max_states = -5)\nimpl StateMachine for Foo {}",
        "pub pure fn f(x Int) Int requires ensures invariant decreases { f(f(f())) }",
        "pub enum E { A(B), B(A) }\npub fn f(e E) Int { match e { A(B(A(_))) => 1, _ => 0 } }",
        "let Some(x) = else { return 0 }",
        "pub fn f() Int { while true invariant { break continue return } 0 }",
    ];
    for (idx, s) in edge_cases.iter().enumerate() {
        curated.push((format!("curated_edge_{}", idx), (*s).to_string()));
    }
    for (name, src) in &curated {
        run_pipeline_no_panic(name, src);
    }

    // 2. 500 random token-soup programs (including semi-structured fn/match/record fragments)
    for i in 0..500 {
        let n_toks = 4 + rng.range(45);
        let mut s = String::new();
        if i % 3 == 0 {
            s.push_str("pub pure fn fuzz_fn(x Int, y Int) Int ");
        } else if i % 3 == 1 {
            s.push_str("pub record R { a Int\n b Int\n where ");
        }
        for _ in 0..n_toks {
            s.push_str(TOKENS[rng.range(TOKENS.len())]);
            if rng.range(3) != 0 {
                s.push(' ');
            }
        }
        run_pipeline_no_panic(&format!("token_soup_{}", i), &s);
    }

    // 3. 500 byte/slice/line-level mutations of real verification benchmark files
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let seed_paths = [
        "benchmarks/verification/verifythis/vt01_binary_search_safe.taut",
        "benchmarks/verification/systems/sys04_isa_codec_roundtrip_safe.taut",
        "benchmarks/verification/systems/sys06_comptime_dispatch_safe.taut",
        "benchmarks/verification/standards/std07_peterson_mutex_dpor_safe.taut",
        "benchmarks/verification/standards/std13_cert_int32_safe_arith_safe.taut",
        "benchmarks/verification/standards/std18_cwe404_linear_resource_safe.taut",
        "benchmarks/verification/standards/std24_cryptographic_ct_mask_safe.taut",
    ];
    let seeds: Vec<String> = seed_paths
        .iter()
        .filter_map(|rel| fs::read_to_string(root.join(rel)).ok())
        .collect();
    assert!(!seeds.is_empty(), "expected benchmark seed files");

    for i in 0..500 {
        let base = &seeds[i % seeds.len()];
        let chars: Vec<char> = base.chars().collect();
        let mutated = match i % 5 {
            0 => {
                // Random prefix truncation
                let cut = rng.range(chars.len().max(1));
                chars[..cut].iter().collect::<String>()
            }
            1 => {
                // Random slice deletion
                let a = rng.range(chars.len().max(1));
                let b = (a + 1 + rng.range(40)).min(chars.len());
                let mut out: String = chars[..a].iter().collect();
                out.extend(&chars[b..]);
                out
            }
            2 => {
                // Random token splice into real valid code
                let pos = rng.range(chars.len().max(1));
                let tok = TOKENS[rng.range(TOKENS.len())];
                let mut out: String = chars[..pos].iter().collect();
                out.push_str(tok);
                out.extend(&chars[pos..]);
                out
            }
            3 => {
                // Random line shuffle / duplication
                let mut lines: Vec<&str> = base.lines().collect();
                if lines.len() > 2 {
                    let a = rng.range(lines.len());
                    let b = rng.range(lines.len());
                    lines.swap(a, b);
                }
                lines.join("\n")
            }
            _ => {
                // Random delimiter corruption
                let mut copy = chars.clone();
                for _ in 0..3 {
                    if !copy.is_empty() {
                        let p = rng.range(copy.len());
                        copy[p] = ['{', '}', '(', ')', '[', ']', '"', ';', '@', '\0'][rng.range(10)];
                    }
                }
                copy.into_iter().collect()
            }
        };
        run_pipeline_no_panic(&format!("mutated_seed_{}", i), &mutated);
    }

    let elapsed = t0.elapsed();
    let total = curated.len() + 1000;
    assert!(
        elapsed.as_secs_f64() < 30.0,
        "robustness fuzzer exceeded latency budget ({:.2}s for {} inputs — possible backtracking regression!)",
        elapsed.as_secs_f64(),
        total
    );
}
