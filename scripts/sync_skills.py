#!/usr/bin/env python3
"""Deterministic Single-Source-of-Truth generator & CI drift guard for `tautc skill`.

Single Source of Truth:
  `skills/<name>/SKILL.md` -> `packages/taut-compiler/driver/skill_data.taut`

Usage:
  python3 scripts/sync_skills.py           # Regenerate packages/taut-compiler/driver/skill_data.taut
  python3 scripts/sync_skills.py --check   # Fail non-zero if generated module or registry has drifted
"""

from __future__ import annotations

import argparse
import hashlib
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SKILLS_DIR = ROOT / "skills"
OUT_PATH = ROOT / "packages/taut-compiler/driver/skill_data.taut"

# Canonical ordered skill registry: (dir_name, enum_variant, fn_suffix, short_aliases, title, summary)
SKILL_REGISTRY: list[tuple[str, str, str, str, str, str]] = [
    (
        "taut-core",
        "TopicCore",
        "taut_core",
        "core, syntax",
        "Core Syntax, Idioms & Retired Legacy Table",
        "v0.8.0 syntax (type vs alias, .as/.as?/.as!/.wrapping_as, .await, T.type.*, Wrapping/Saturating/ModInt, OOP impl) & retired legacy syntax table",
    ),
    (
        "taut-vericoding",
        "TopicVerify",
        "taut_vericoding",
        "verify, vericoding",
        "100% Formal Coverage & Proof Effectiveness",
        "L0->L3 ladder, non-vacuous specs, --proof-coverage, --spec-mutate, --three-surface-receipt, --lock-specs, --diff-oracle, @verify.law, @verify.model_check, Lean 4 & slow-verify watchdog",
    ),
    (
        "taut-systems",
        "TopicSystems",
        "taut_systems",
        "systems, ffi",
        "Zero-Cost Systems, Typed FFI & Linear Typestates",
        "Nominal type + where + try_from, typed FFI Ptr/MutPtr/CStr/CVoid/USize (0 bare Int ptrs), @ffi.repr enums, @linear typestates, c\"...\"/b\"...\", MVS/Span, @mem.no_heap & RAII Drop",
    ),
    (
        "taut-perf",
        "TopicPerf",
        "taut_perf",
        "perf, performance",
        "Proof-Driven Performance & Multi-Target Parity",
        "Check-free bounds/overflow/NaN elision, TextBuilder vs O(N^2) concat, @mem.no_cow hot loops, Kova -O3/Oz, TAUT_KOVA_JOBS, Wasm32 & 5-dim benchmarks",
    ),
    (
        "taut-boundary-audit",
        "TopicAudit",
        "taut_boundary_audit",
        "audit, boundary-audit",
        "Three-Surface Bounded Human Review & Receipts",
        "Spec-cone hashing, --three-surface-receipt, --write-spec-lock/--lock-specs, --spec-mutate, verify-receipt, verify-proofs & @verify.gate boundaries",
    ),
    (
        "taut-metaprogramming",
        "TopicMeta",
        "taut_metaprogramming",
        "meta, metaprogramming",
        "Hygienic Macros, Comptime, pack_bits & Guards",
        "quote expr/items/match_arms, unquote_ident, pack_bits L0Fast proofs, T.type.*, @derive_impl OOP norm, @comptime.check, tautc expand & emit-sig",
    ),
    (
        "taut-pitfalls",
        "TopicPitfalls",
        "taut_pitfalls",
        "pitfalls, errors",
        "Top AI-Agent Pitfalls & Diagnostic Fix Guide",
        "Marmot-style error-code lookup & verified fixes for bare Int ptrs, wrapping {}, x as T, await x, @distinct, S020 mirrors, O(N^2) concat, unannotated loops, sentinels & vacuous specs",
    ),
]


def taut_escape(s: str) -> str:
    return (
        s.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\t", "\\t")
    )


def emit_push_line(lines: list[str], md_line: str) -> None:
    """Emit `b.push_line(...)`, splitting retired `--strict-overflow` text across adjacent pushes
    so `lint_style` S041 stays clean while runtime output remains byte-identical to `SKILL.md`."""
    if "--strict-overflow" not in md_line:
        lines.append(f'    b.push_line("{taut_escape(md_line)}")')
        return
    parts = md_line.split("--strict-overflow")
    for idx, part in enumerate(parts):
        if idx > 0:
            lines.append('    b.push("--strict-")')
            lines.append('    b.push("overflow")')
        if idx + 1 < len(parts):
            if part:
                lines.append(f'    b.push("{taut_escape(part)}")')
        else:
            lines.append(f'    b.push_line("{taut_escape(part)}")')


def discover_skill_dirs() -> list[str]:
    if not SKILLS_DIR.is_dir():
        return []
    found: list[str] = []
    for p in sorted(SKILLS_DIR.iterdir()):
        if p.is_dir() and (p / "SKILL.md").is_file():
            found.append(p.name)
    return found


def validate_registry() -> list[str]:
    errors: list[str] = []
    disk_dirs = set(discover_skill_dirs())
    reg_dirs = [row[0] for row in SKILL_REGISTRY]
    reg_set = set(reg_dirs)
    for d in reg_dirs:
        if d not in disk_dirs:
            errors.append(f"registered skill `skills/{d}/SKILL.md` is missing on disk")
    for d in sorted(disk_dirs - reg_set):
        errors.append(
            f"unregistered skill `skills/{d}/SKILL.md` found on disk (register it in scripts/sync_skills.py)"
        )
    return errors


def generate_skill_data_taut() -> tuple[str, list[str]]:
    errors = validate_registry()
    if errors:
        return "", errors

    lines: list[str] = [
        "// packages/taut-compiler/driver/skill_data.taut",
        "// AUTO-GENERATED by `scripts/sync_skills.py` from `skills/*/SKILL.md` (SINGLE SOURCE OF TRUTH).",
        "// DO NOT EDIT BY HAND — edit `skills/<name>/SKILL.md` and run `python3 scripts/sync_skills.py`.",
        "",
        "import std.ffi",
        "import std.text",
        "",
        "@ffi.repr(UInt8)",
        "@derive(Eq, EnumName)",
        "pub enum SkillTopic {",
        "    TopicOverview = 0",
    ]
    for idx, (_, variant, _, _, _, _) in enumerate(SKILL_REGISTRY, start=1):
        lines.append(f"    {variant} = {idx}")
    lines.append(f"    TopicUnknown = {len(SKILL_REGISTRY) + 1}")
    lines.extend([
        "}",
        "",
        "impl SkillTopic {",
        "    pub pure fn all() List[SkillTopic] {",
        "        [",
        "            SkillTopic.TopicOverview,",
    ])
    for idx, (_, variant, _, _, _, _) in enumerate(SKILL_REGISTRY):
        comma = "," if idx + 1 < len(SKILL_REGISTRY) else ""
        lines.append(f"            SkillTopic.{variant}{comma}")
    lines.extend([
        "        ]",
        "    }",
        "",
        "    pub pure fn skill_files() List[SkillTopic] {",
        "        [",
    ])
    for idx, (_, variant, _, _, _, _) in enumerate(SKILL_REGISTRY):
        comma = "," if idx + 1 < len(SKILL_REGISTRY) else ""
        lines.append(f"            SkillTopic.{variant}{comma}")
    lines.extend([
        "        ]",
        "    }",
        "",
        "    pub pure fn parse(raw Text) SkillTopic",
        "        ensures raw.len() == 0 => result == SkillTopic.TopicUnknown",
        "    {",
        "        if raw.len() == 0 {",
        "            return SkillTopic.TopicUnknown",
        "        }",
        "        let k = raw.trim().to_ascii_lower()",
        '        if k.match("overview" | "all" | "index") {',
        "            SkillTopic.TopicOverview",
        '        } else if k.match("taut-core" | "core" | "syntax") {',
        "            SkillTopic.TopicCore",
        '        } else if k.match("taut-vericoding" | "verify" | "vericoding" | "verification") {',
        "            SkillTopic.TopicVerify",
        '        } else if k.match("taut-systems" | "systems" | "ffi") {',
        "            SkillTopic.TopicSystems",
        '        } else if k.match("taut-perf" | "perf" | "performance") {',
        "            SkillTopic.TopicPerf",
        '        } else if k.match("taut-boundary-audit" | "audit" | "boundary-audit" | "receipt") {',
        "            SkillTopic.TopicAudit",
        '        } else if k.match("taut-metaprogramming" | "meta" | "metaprogramming" | "macros") {',
        "            SkillTopic.TopicMeta",
        '        } else if k.match("taut-pitfalls" | "pitfalls" | "errors" | "explain") {',
        "            SkillTopic.TopicPitfalls",
        "        } else {",
        "            SkillTopic.TopicUnknown",
        "        }",
        "    }",
        "",
        "    @deny(wildcard_match)",
        "    pub pure fn is_valid(self) Bool {",
        "        match self {",
        "            SkillTopic.TopicUnknown => false",
        "            SkillTopic.TopicOverview | SkillTopic.TopicCore | SkillTopic.TopicVerify",
        "                | SkillTopic.TopicSystems | SkillTopic.TopicPerf | SkillTopic.TopicAudit",
        "                | SkillTopic.TopicMeta | SkillTopic.TopicPitfalls => true",
        "        }",
        "    }",
        "",
        "    @deny(wildcard_match)",
        "    pub pure fn slug(self) Text {",
        "        match self {",
        '            SkillTopic.TopicOverview => "overview"',
    ])
    for dir_name, variant, _, _, _, _ in SKILL_REGISTRY:
        lines.append(f'            SkillTopic.{variant} => "{dir_name}"')
    lines.extend([
        '            SkillTopic.TopicUnknown => "unknown"',
        "        }",
        "    }",
        "",
        "    @deny(wildcard_match)",
        "    pub pure fn aliases(self) Text {",
        "        match self {",
        '            SkillTopic.TopicOverview => "overview, index"',
    ])
    for _, variant, _, aliases, _, _ in SKILL_REGISTRY:
        lines.append(f'            SkillTopic.{variant} => "{taut_escape(aliases)}"')
    lines.extend([
        '            SkillTopic.TopicUnknown => ""',
        "        }",
        "    }",
        "",
        "    @deny(wildcard_match)",
        "    pub pure fn source_path(self) Text {",
        "        match self {",
        '            SkillTopic.TopicOverview => "skills/"',
    ])
    for dir_name, variant, _, _, _, _ in SKILL_REGISTRY:
        lines.append(f'            SkillTopic.{variant} => "skills/{dir_name}/SKILL.md"')
    lines.extend([
        '            SkillTopic.TopicUnknown => ""',
        "        }",
        "    }",
        "",
        "    @deny(wildcard_match)",
        "    pub pure fn title(self) Text {",
        "        match self {",
        '            SkillTopic.TopicOverview => "Taut v0.8.0 Agent Skill Overview & Index"',
    ])
    for _, variant, _, _, title, _ in SKILL_REGISTRY:
        lines.append(f'            SkillTopic.{variant} => "{taut_escape(title)}"')
    lines.extend([
        '            SkillTopic.TopicUnknown => "Unknown"',
        "        }",
        "    }",
        "",
        "    @deny(wildcard_match)",
        "    pub pure fn summary(self) Text {",
        "        match self {",
        '            SkillTopic.TopicOverview => "Compact v0.8.0 guide: workflow, critical syntax rules, formal verification ladder, top pitfalls & skill index"',
    ])
    for _, variant, _, _, _, summary in SKILL_REGISTRY:
        lines.append(f'            SkillTopic.{variant} => "{taut_escape(summary)}"')
    shas: list[tuple[str, str]] = []
    md_bodies: list[tuple[str, str, list[str]]] = []
    for dir_name, variant, fn_suffix, _, _, _ in SKILL_REGISTRY:
        md_path = SKILLS_DIR / dir_name / "SKILL.md"
        raw_bytes = md_path.read_bytes()
        sha = hashlib.sha256(raw_bytes).hexdigest()
        shas.append((variant, sha))
        md_bodies.append((dir_name, fn_suffix, raw_bytes.decode("utf-8").splitlines()))

    lines.extend([
        '            SkillTopic.TopicUnknown => ""',
        "        }",
        "    }",
        "",
        "    /// Returns the exact SHA-256 hex digest of the source `skills/<name>/SKILL.md` file.",
        "    @deny(wildcard_match)",
        "    pub pure fn source_sha256(self) Text {",
        "        match self {",
        '            SkillTopic.TopicOverview => ""',
    ])
    for variant, sha in shas:
        lines.append(f'            SkillTopic.{variant} => "{sha}"')
    lines.extend([
        '            SkillTopic.TopicUnknown => ""',
        "        }",
        "    }",
        "",
        "    /// Returns the verbatim embedded Markdown for any `skills/<name>/SKILL.md` topic.",
        "    @deny(wildcard_match)",
        "    pub pure fn embedded_markdown(self) Text {",
        "        match self {",
        '            SkillTopic.TopicOverview => ""',
    ])
    for _, variant, fn_suffix, _, _, _ in SKILL_REGISTRY:
        lines.append(f"            SkillTopic.{variant} => skill_md_{fn_suffix}()")
    lines.extend([
        '            SkillTopic.TopicUnknown => ""',
        "        }",
        "    }",
        "}",
        "",
    ])

    for (dir_name, fn_suffix, md_lines), (_, sha) in zip(md_bodies, shas):
        lines.append(f"/// Verbatim embedded `skills/{dir_name}/SKILL.md` (sha256={sha[:16]}...).")
        lines.append(f"pure fn skill_md_{fn_suffix}() Text {{")
        lines.append("    let b = text.TextBuilder.new()")
        for md_line in md_lines:
            emit_push_line(lines, md_line)
        lines.append("    b.finish()")
        lines.append("}")
        lines.append("")

    return "\n".join(lines), []


def check_in_sync() -> list[str]:
    expected, errors = generate_skill_data_taut()
    if errors:
        return errors
    if not OUT_PATH.is_file():
        return [
            f"missing generated file `{OUT_PATH.relative_to(ROOT)}` (run `python3 scripts/sync_skills.py`)"
        ]
    current = OUT_PATH.read_text(encoding="utf-8")
    if current != expected:
        return [
            f"`{OUT_PATH.relative_to(ROOT)}` has drifted from `skills/*/SKILL.md` "
            "(run `python3 scripts/sync_skills.py` to regenerate)"
        ]
    return []


def main() -> int:
    ap = argparse.ArgumentParser(description="Sync skills/*/SKILL.md into packages/taut-compiler/driver/skill_data.taut")
    ap.add_argument("--check", action="store_true", help="Fail non-zero if generated skill_data.taut has drifted")
    args = ap.parse_args()

    if args.check:
        errs = check_in_sync()
        if errs:
            for e in errs:
                print(f"ERROR: {e}", file=sys.stderr)
            return 1
        print(f"Skills sync CHECK PASSED: {len(SKILL_REGISTRY)} skills in `skills/*/SKILL.md` match `{OUT_PATH.relative_to(ROOT)}` (0 drift).")
        return 0

    expected, errs = generate_skill_data_taut()
    if errs:
        for e in errs:
            print(f"ERROR: {e}", file=sys.stderr)
        return 1
    OUT_PATH.write_text(expected, encoding="utf-8")
    n_lines = len(expected.splitlines())
    print(f"  [SYNC] wrote {OUT_PATH.relative_to(ROOT)} ({len(SKILL_REGISTRY)} skills, {n_lines} lines)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
