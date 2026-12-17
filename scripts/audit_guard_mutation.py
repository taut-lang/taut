#!/usr/bin/env python3
"""Automated Guard-Mutation Auditor for Taut's Fail-Closed Security & Soundness Guards (D-24).

Inspired by Google Anneal's guard-mutation CI check:
Temporarily mutates critical fail-closed guards inside an isolated ephemeral copy (never
touching the caller's working tree) and runs the corresponding targeted negative-control tests.
Every mutation MUST cause the test suite to FAIL (`KILLED`); if any mutated guard still passes
tests (`SURVIVED`), that guard is dead, bypassed, or untested and this script exits 1.
"""
from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


@dataclass(frozen=True)
class GuardMutation:
    id: str
    rel_path: str
    needle: str
    replacement: str
    test_cmd: tuple[str, ...]


MUTATIONS: tuple[GuardMutation, ...] = (
    GuardMutation(
        id="G1_unquote_ident_lexer_guard",
        rel_path="crates/taut-syntax/src/comptime/eval.rs",
        needle='pub(super) fn validate_unquote_ident(name: &str) -> Result<(), String> {',
        replacement='pub(super) fn validate_unquote_ident(name: &str) -> Result<(), String> {\n    if true { return Ok(()); }',
        test_cmd=(
            "cargo",
            "test",
            "-p",
            "taut-syntax",
            "--lib",
            "unquote_ident_in_quote_items_decl_names_and_soundness_guards",
        ),
    ),
    GuardMutation(
        id="G2_post_expansion_closure_sentinel_guard",
        rel_path="crates/taut-syntax/src/desugar.rs",
        needle='if name.starts_with(crate::UNQUOTE_IDENT_NAME_PREFIX) {',
        replacement='if false && name.starts_with(crate::UNQUOTE_IDENT_NAME_PREFIX) {',
        test_cmd=(
            "cargo",
            "test",
            "-p",
            "taut-syntax",
            "--lib",
            "unquote_ident_in_quote_items_decl_names_and_soundness_guards",
        ),
    ),
    GuardMutation(
        id="G3_receipt_sha256_integrity_guard",
        rel_path="crates/taut-verify/src/receipt.rs",
        needle='if receipt.receipt_sha256 != expected {',
        replacement='if false && receipt.receipt_sha256 != expected {',
        test_cmd=(
            "cargo",
            "test",
            "-p",
            "taut-verify",
            "--lib",
            "receipt::tests::receipt_propagates_transitive_unsafe_and_ffi_assumptions_and_rejects_tampering",
        ),
    ),
    GuardMutation(
        id="G4_proof_kernel_rule_verifier_guard",
        rel_path="crates/taut-prove/src/proof_kernel.rs",
        needle='pub fn verify_kernel_rule(rule: &KernelRule, cert_dir: Option<&Path>) -> Result<(), String> {',
        replacement='pub fn verify_kernel_rule(rule: &KernelRule, cert_dir: Option<&Path>) -> Result<(), String> {\n    if true { return Ok(()); }',
        test_cmd=(
            "cargo",
            "test",
            "-p",
            "taut-prove",
            "--lib",
            "proof_kernel::resolution_kernel_tests::kernel_audits_valid_rup_resolution_and_rejects_tampered_proofs",
        ),
    ),
    GuardMutation(
        id="G5_alethe_verifier_guard",
        rel_path="crates/taut-prove/src/alethe.rs",
        needle='    let mut allowed_premises: BTreeSet<AletheExpr> = BTreeSet::new();',
        replacement='    if true { return Ok(AletheCheckStats { assumes_checked: 0, steps_checked: 0, rules_used: Vec::new() }); }\n    let mut allowed_premises: BTreeSet<AletheExpr> = BTreeSet::new();',
        test_cmd=(
            "cargo",
            "test",
            "-p",
            "taut-prove",
            "--lib",
            "alethe::tests::alethe_kernel_rejects_tampered_assumptions_farkas_and_congruence_fail_closed",
        ),
    ),
    GuardMutation(
        id="G6_standalone_resolve_ident_scope_guard",
        rel_path="crates/taut-verify/src/resolve.rs",
        needle='    fn is_value_ident_resolved(\n        &self,\n        name: &str,\n        locals: &BTreeSet<String>,\n        type_params: &BTreeSet<String>,\n    ) -> bool {',
        replacement='    fn is_value_ident_resolved(\n        &self,\n        name: &str,\n        locals: &BTreeSet<String>,\n        type_params: &BTreeSet<String>,\n    ) -> bool {\n        if true { return true; }',
        test_cmd=(
            "cargo",
            "test",
            "-p",
            "taut-verify",
            "--test",
            "verifier_suite",
            "part_09_bitfields_and_round5::scope_leak_undefined_ident_and_field_compound_assign_soundness_matrix",
        ),
    ),
    GuardMutation(
        id="G7_field_assign_unknown_field_guard",
        rel_path="crates/taut-verify/src/checker/fn_check_assign_field.rs",
        needle='                                        let Some(fdecl) = field_decl else {',
        replacement='                                        let Some(fdecl) = field_decl else {\n                                            if true { return; }',
        test_cmd=(
            "cargo",
            "test",
            "-p",
            "taut-verify",
            "--test",
            "verifier_suite",
            "part_09_bitfields_and_round5::scope_leak_undefined_ident_and_field_compound_assign_soundness_matrix",
        ),
    ),
    GuardMutation(
        id="G8_standalone_resolve_type_guard",
        rel_path="crates/taut-verify/src/resolve.rs",
        needle='    fn is_known_type(&self, name: &str, type_params: &BTreeSet<String>) -> bool {',
        replacement='    fn is_known_type(&self, name: &str, type_params: &BTreeSet<String>) -> bool {\n        if true { return true; }',
        test_cmd=(
            "cargo",
            "test",
            "-p",
            "taut-verify",
            "--test",
            "verifier_suite",
            "part_09_bitfields_and_round5::standalone_resolve_pass_rejects_unknown_types_record_lits_and_unit_as_int",
        ),
    ),
    GuardMutation(
        id="G9_pack_bits_overlap_guard",
        rel_path="crates/taut-syntax/src/parser/match_and_bits.rs",
        needle='                if (used_mask & field_bit_mask) != 0 {',
        replacement='                if false && (used_mask & field_bit_mask) != 0 {',
        test_cmd=(
            "cargo",
            "test",
            "-p",
            "taut-syntax",
            "--lib",
            "d27_quote_match_arms_and_pack_bits_closure_guards",
        ),
    ),
    GuardMutation(
        id="G10_quote_match_arms_closure_guard",
        rel_path="crates/taut-syntax/src/desugar.rs",
        needle='            ExprKind::QuoteMatchArms(_) => Some(format!(\n                "post-expansion closure violation in `{}`: unexpanded `ExprKind::QuoteMatchArms` at {}",\n                self.ctx, expr.span\n            )),',
        replacement='            ExprKind::QuoteMatchArms(_) => None,',
        test_cmd=(
            "cargo",
            "test",
            "-p",
            "taut-syntax",
            "--lib",
            "d27_quote_match_arms_and_pack_bits_closure_guards",
        ),
    ),
)


def main() -> int:
    # Copy only Cargo workspace manifests + crates/ into a clean temp dir while sharing target/
    # so mutation checks NEVER touch the live working tree and compile incrementally in ~2s each!
    shared_target = Path(os.environ.get("CARGO_TARGET_DIR", str(ROOT / "target")))
    with tempfile.TemporaryDirectory(prefix="taut_guard_mut_") as td:
        sandbox = Path(td)
        for fname in ("Cargo.toml", "Cargo.lock"):
            src = ROOT / fname
            if src.exists():
                shutil.copy2(src, sandbox / fname)
        shutil.copytree(ROOT / "crates", sandbox / "crates")
        for opt_dir in ("std", "packages", "skills", "docs", "scripts"):
            src_d = ROOT / opt_dir
            if src_d.is_dir():
                os.symlink(src_d, sandbox / opt_dir)

        env = os.environ.copy()
        env["CARGO_TARGET_DIR"] = str(shared_target)

        survived: list[str] = []
        for m in MUTATIONS:
            target_file = sandbox / m.rel_path
            orig = target_file.read_text(encoding="utf-8")
            if m.needle not in orig:
                print(
                    f"  [ERROR] {m.id}: needle not found in {m.rel_path}",
                    file=sys.stderr,
                )
                return 2
            mutated = orig.replace(m.needle, m.replacement, 1)
            target_file.write_text(mutated, encoding="utf-8")
            try:
                proc = subprocess.run(
                    m.test_cmd,
                    cwd=sandbox,
                    env=env,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                )
            finally:
                target_file.write_text(orig, encoding="utf-8")

            if "running 0 tests" in proc.stdout:
                print(
                    f"  [ZERO-TESTS - FAIL] {m.id}: test filter matched 0 tests (no-security-theater violation!)",
                    file=sys.stderr,
                )
                return 2
            if proc.returncode == 0:
                print(f"  [SURVIVED - FAIL] {m.id}: tests PASSED despite neutralized guard in {m.rel_path}!")
                survived.append(m.id)
            elif "test result: FAILED" not in proc.stdout:
                print(
                    f"  [COMPILE-ERR - FAIL] {m.id}: mutation failed to compile (not a real test kill!):\n{proc.stderr[-600:]}",
                    file=sys.stderr,
                )
                return 2
            else:
                print(f"  [KILLED - OK]     {m.id}: compiled cleanly & negative controls FAILED as expected ({m.rel_path})")

        if survived:
            print(
                f"Guard-mutation audit FAILED: {len(survived)} guard(s) survived mutation: {survived}",
                file=sys.stderr,
            )
            return 1
        print(f"  [OK] Guard-mutation audit PASSED ({len(MUTATIONS)}/{len(MUTATIONS)} guards killed by negative controls)")
        return 0


if __name__ == "__main__":
    sys.exit(main())
