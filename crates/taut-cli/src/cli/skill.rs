use std::process::ExitCode;

struct EmbeddedSkill {
    name: &'static str,
    summary: &'static str,
    content: &'static str,
}

const SKILLS: &[EmbeddedSkill] = &[
    EmbeddedSkill {
        name: "taut-core",
        summary: "Core syntax (35 keywords), D-26 directory packages, MVS/Biased-RC, pack_bits, @derive(FromRepr,Name) & Kova/LLVM builds",
        content: include_str!("../../../../skills/taut-core/SKILL.md"),
    },
    EmbeddedSkill {
        name: "taut-vericoding",
        summary: "L0/L1/L2/L3 proofs, @verify.checkfree, --mir-verify, --export-lean4, live cvc5 Alethe 2.0 & 11 Lean 4 theorems",
        content: include_str!("../../../../skills/taut-vericoding/SKILL.md"),
    },
    EmbeddedSkill {
        name: "taut-metaprogramming",
        summary: "Hygienic quote expr/items/match_arms, unquote_ident(expr), pack_bits, Stage-1 comptime & @comptime.check guards",
        content: include_str!("../../../../skills/taut-metaprogramming/SKILL.md"),
    },
    EmbeddedSkill {
        name: "taut-boundary-audit",
        summary: "Two-surface bounded human review via Verification Receipts, Spec Cone Hash, receipt diff & --validate-lowering",
        content: include_str!("../../../../skills/taut-boundary-audit/SKILL.md"),
    },
];

pub(crate) fn cmd_skill(args: &[String]) -> ExitCode {
    if args.is_empty() || args[0] == "list" {
        println!("Built-in Taut Agent Skills (`taut skill show <name>`):\n");
        for s in SKILLS {
            println!("  {:<22} {}", s.name, s.summary);
        }
        return ExitCode::SUCCESS;
    }
    let target = if args[0] == "show" {
        match args.get(1) {
            Some(name) => name.as_str(),
            None => {
                eprintln!("usage: taut skill show <name> (run `taut skill list` to see available skills)");
                return ExitCode::from(2);
            }
        }
    } else {
        args[0].as_str()
    };
    if let Some(sk) = SKILLS.iter().find(|s| s.name == target) {
        print!("{}", sk.content);
        ExitCode::SUCCESS
    } else {
        let names: Vec<&str> = SKILLS.iter().map(|s| s.name).collect();
        eprintln!(
            "unknown skill `{}` (available: {})",
            target,
            names.join(", ")
        );
        ExitCode::from(2)
    }
}
