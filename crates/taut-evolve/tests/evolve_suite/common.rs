use taut_evolve::*;
use taut_syntax::*;


    /// Exercise both public entry points with the same fields, bodies and declarations.
    pub(super) fn check_both(
        old_fields: &str,
        new_fields: &str,
        helpers: &str,
        up: &str,
        down: &str,
        reup: Option<(&str, &str)>,
        retain: &[String],
        loss: &[String],
    ) -> LensVerification {
        let statements = |old: &str, new: &str, pure: bool| {
            let mut mig_attr = String::new();
            let mut down_attrs = String::new();
            if !pure {
                let reup_kv = if reup.is_some() { ", reup = reup" } else { "" };
                mig_attr = format!(
                    "@evolve.migration(entity = \"E\", from = \"v1\", to = \"v2\", down = down{reup_kv})\n"
                );
                for f in retain {
                    down_attrs.push_str(&format!("@evolve.retain(n.{f})\n"));
                }
                for f in loss {
                    down_attrs.push_str(&format!("@evolve.allow_loss(n.{f})\n"));
                }
            }
            let mut fns = format!(
                "{mig_attr}pub pure fn up(o {old}) {new} {{ {up} }}\n{down_attrs}pub pure fn down(n {new}) {old} {{ {down} }}"
            );
            if let Some((args, body)) = reup {
                fns.push_str(&format!("\npub pure fn reup(o {old}{args}) {new} {{ {body} }}"));
            }
            fns.replace("OLD", old).replace("NEW", new)
        };
        let old = parse(&format!("import taut_evolve.evolve\n@evolve.schema(\"E\") pub record E {{ {old_fields} }}")).unwrap();
        let new = parse(&format!(
            "import taut_evolve.evolve\n@evolve.schema(\"E\") pub record E {{ {new_fields} }}\n{helpers}\n{}",
            statements("E@v1", "E@v2", false)
        ))
        .unwrap();
        let report = check_evolution(&old, &new);
        let lens = report.entities[0].lens_verified.as_ref().unwrap();
        assert_eq!(
            report.safe_to_release,
            lens.totality_proved && lens.roundtrip_proved && lens.reup_proved.unwrap_or(true)
        );
        let pure = parse(&format!(
            "pub record Old {{ {old_fields} }} pub record New {{ {new_fields} }}
            {helpers} {}",
            statements("Old", "New", true)
        ))
        .unwrap();
        let other = verify_pure_migration_fns(
            &pure,
            "Old",
            "New",
            "up",
            "down",
            reup.map(|_| "reup"),
            retain,
            loss,
        )
        .unwrap();
        assert_eq!(
            (
                lens.totality_proved,
                lens.roundtrip_proved,
                lens.reup_proved
            ),
            (
                other.totality_proved,
                other.roundtrip_proved,
                other.reup_proved
            ),
            "{other:?}"
        );
        lens.clone()
    }

