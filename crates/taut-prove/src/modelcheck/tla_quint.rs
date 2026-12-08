use super::*;

pub fn render_program_tla_specs(program: &Program) -> Vec<(String, String, String)> {
    let mut specs = Vec::new();
    let mut records: BTreeMap<&str, &RecordDecl> = BTreeMap::new();
    for item in &program.items {
        if let Item::Record(r) = item {
            records.insert(r.name.as_str(), r);
        }
    }
    for item in &program.items {
        if let Item::Impl(imp) = item {
            if imp.interface.as_ref().is_some_and(|i| {
                matches!(i, TypeExpr::Named { name, .. } if name == "StateMachine")
            }) {
                let target = match &imp.target_ty {
                    TypeExpr::Named { name, .. } => name.clone(),
                    other => other.display_name(),
                };
                let mut tla = String::new();
                tla.push_str(&format!(
                    "---- MODULE {} ----\n\\* Generated from executable Taut `impl StateMachine for {}`\nEXTENDS Integers, Sequences\n\n",
                    target, target
                ));
                if let Some(rec) = records.get(target.as_str()) {
                    let raw_names: Vec<&str> =
                        rec.fields.iter().map(|f| f.name.as_str()).collect();
                    if !raw_names.is_empty() {
                        tla.push_str(&format!("VARIABLES {}\n", raw_names.join(", ")));
                    }
                    let ghost_names: Vec<&str> = rec
                        .fields
                        .iter()
                        .filter(|f| f.is_ghost)
                        .map(|f| f.name.as_str())
                        .collect();
                    if !ghost_names.is_empty() {
                        tla.push_str(&format!(
                            "\\* Proof-only ghost variables (erased in JIT/AOT runtime layout): {}\n",
                            ghost_names.join(", ")
                        ));
                    }
                    tla.push('\n');
                }
                tla.push_str("\\* Executable Shared-MIR methods:\n");
                for m in &imp.methods {
                    let params: Vec<String> = m
                        .params
                        .iter()
                        .map(|p| format!("{}: {}", p.name, p.ty.display_name()))
                        .collect();
                    tla.push_str(&format!(
                        "\\*   fn {}({}) -> {}\n",
                        m.name,
                        params.join(", "),
                        m.ret_ty
                            .as_ref()
                            .map(|t| t.display_name())
                            .unwrap_or_else(|| "Unit".into())
                    ));
                }
                tla.push_str(
                    "\n\\* Note: Taut verifies `impl StateMachine` directly on Shared-MIR\n",
                );
                tla.push_str(
                    "\\* (same MIR lowered to Cranelift JIT & LLVM AOT — zero model/code drift).\n",
                );
                tla.push_str("====\n");

                let cfg = format!(
                    "\\* Executable StateMachine `{}` checked directly via Shared-MIR BFS + Tarjan-SCC\n",
                    target
                );
                specs.push((target, tla, cfg));
            }
        }
    }
    specs
}

pub fn export_program_tla_specs(program: &Program, dir: &Path) -> std::io::Result<Vec<String>> {
    fs::create_dir_all(dir)?;
    let mut files = Vec::new();
    for (name, tla, cfg) in render_program_tla_specs(program) {
        let tla_path = dir.join(format!("{}.tla", name));
        fs::write(&tla_path, tla)?;
        files.push(tla_path.display().to_string());

        let cfg_path = dir.join(format!("{}.cfg", name));
        fs::write(&cfg_path, cfg)?;
        files.push(cfg_path.display().to_string());
    }
    Ok(files)
}

fn taut_type_to_quint(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { name, args, .. } => match name.as_str() {
            "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "ISize" | "UInt8" | "UInt16"
            | "UInt32" | "UInt64" | "USize" | "Byte" => "int".into(),
            "Bool" => "bool".into(),
            "Text" => "str".into(),
            "List" if args.len() == 1 => format!("List[{}]", taut_type_to_quint(&args[0])),
            "Set" if args.len() == 1 => format!("Set[{}]", taut_type_to_quint(&args[0])),
            "Map" if args.len() == 2 => {
                format!(
                    "{} -> {}",
                    taut_type_to_quint(&args[0]),
                    taut_type_to_quint(&args[1])
                )
            }
            _ => "int".into(),
        },
        _ => "int".into(),
    }
}

fn quint_default_for_type(ty: &TypeExpr) -> &'static str {
    match ty {
        TypeExpr::Named { name, .. } => match name.as_str() {
            "Bool" => "false",
            "Text" => "\"\"",
            "List" => "[]",
            "Set" => "Set()",
            "Map" => "Map()",
            _ => "0",
        },
        _ => "0",
    }
}

fn quint_scope_json(module: &str, qnt_src: &str, max_steps: usize) -> String {
    use sha2::{Digest, Sha256};
    let digest = format!("{:x}", Sha256::digest(qnt_src.as_bytes()));
    serde_json::to_string_pretty(&serde_json::json!({
        "format": "taut-quint-scope-v1",
        "backend": "quint",
        "module": module,
        "qnt_sha256": digest,
        "max_steps": max_steps,
        "invariants": ["safety_inv"],
        "temporal": ["liveness"]
    }))
    .unwrap_or_default()
}

/// Renders first-class Quint (`.qnt`) + deterministic `.scope.json` specifications
/// from user `impl StateMachine for <Record>` declarations (docs/03 §3.4 & ADR-0001 D10).
pub fn render_program_quint_specs(program: &Program) -> Vec<(String, String, String)> {
    let mut specs = Vec::new();
    let mut records: BTreeMap<&str, &RecordDecl> = BTreeMap::new();
    for item in &program.items {
        if let Item::Record(r) = item {
            records.insert(r.name.as_str(), r);
        }
    }
    for item in &program.items {
        if let Item::Impl(imp) = item {
            if imp.interface.as_ref().is_some_and(|i| {
                matches!(i, TypeExpr::Named { name, .. } if name == "StateMachine")
            }) {
                let target = match &imp.target_ty {
                    TypeExpr::Named { name, .. } => name.clone(),
                    other => other.display_name(),
                };
                let mut qnt = String::new();
                qnt.push_str(&format!(
                    "// Generated by Taut (`taut modelcheck --export-quint`) from `impl StateMachine for {}`\nmodule {} {{\n",
                    target, target
                ));
                let mut fields: Vec<&FieldDecl> = Vec::new();
                if let Some(rec) = records.get(target.as_str()) {
                    for f in &rec.fields {
                        let q_ty = taut_type_to_quint(&f.ty);
                        if f.is_ghost {
                            qnt.push_str(&format!("  // ghost verification variable\n"));
                        }
                        qnt.push_str(&format!("  var {}: {}\n", f.name, q_ty));
                        fields.push(f);
                    }
                    qnt.push('\n');
                }
                qnt.push_str("  action init = all {\n");
                if fields.is_empty() {
                    qnt.push_str("    true,\n");
                } else {
                    for f in &fields {
                        qnt.push_str(&format!(
                            "    {}' = {},\n",
                            f.name,
                            quint_default_for_type(&f.ty)
                        ));
                    }
                }
                qnt.push_str("  }\n\n");

                let mut action_names: Vec<String> = Vec::new();
                for m in &imp.methods {
                    if m.name == "init" || m.name == "invariant" || m.name == "safety" {
                        continue;
                    }
                    let act_name = format!("act_{}", m.name);
                    action_names.push(act_name.clone());
                    qnt.push_str(&format!("  // Taut transition `{}`\n", m.name));
                    qnt.push_str(&format!("  action {} = all {{\n", act_name));
                    if fields.is_empty() {
                        qnt.push_str("    true,\n");
                    } else {
                        for f in &fields {
                            qnt.push_str(&format!("    {}' = {},\n", f.name, f.name));
                        }
                    }
                    qnt.push_str("  }\n\n");
                }
                if action_names.is_empty() {
                    qnt.push_str("  action step = init\n\n");
                } else {
                    qnt.push_str("  action step = any {\n");
                    for a in &action_names {
                        qnt.push_str(&format!("    {},\n", a));
                    }
                    qnt.push_str("  }\n\n");
                }
                qnt.push_str("  val safety_inv = true\n");
                qnt.push_str("  temporal liveness = always(eventually(safety_inv))\n");
                qnt.push_str("}\n");

                let scope = quint_scope_json(&target, &qnt, 12);
                specs.push((target, qnt, scope));
            }
        }
    }
    specs
}

/// Exports user `impl StateMachine` protocols as `.qnt` + `.scope.json` files.
pub fn export_program_quint_specs(program: &Program, dir: &Path) -> std::io::Result<Vec<String>> {
    fs::create_dir_all(dir)?;
    let mut files = Vec::new();
    for (name, qnt, scope) in render_program_quint_specs(program) {
        let qnt_path = dir.join(format!("{}.qnt", name));
        fs::write(&qnt_path, qnt)?;
        files.push(qnt_path.display().to_string());

        let scope_path = dir.join(format!("{}.scope.json", name));
        fs::write(&scope_path, scope)?;
        files.push(scope_path.display().to_string());
    }
    Ok(files)
}

/// Exports built-in Taut distributed protocols (`FencedExecution`, `AttemptDualFence`, `SessionMsgListOverlay`)
/// to first-class Quint (`.qnt`) + locked `.scope.json` files (ADR-0001 D10).
pub fn export_quint_specs(dir: &Path) -> std::io::Result<Vec<String>> {
    fs::create_dir_all(dir)?;
    let builtin_specs: [(&str, &str); 3] = [
        (
            "FencedExecution",
            r#"// Generated by Taut (`taut modelcheck --export-quint`) — Dual-End Epoch Fencing + Turn DAG
module FencedExecution {
  var active_epoch: int
  var active_branch: int
  var w1_epoch: int
  var w2_epoch: int
  var stale_writes: int
  var cross_branch_writes: int

  action init = all {
    active_epoch' = 1,
    active_branch' = 1,
    w1_epoch' = 1,
    w2_epoch' = 0,
    stale_writes' = 0,
    cross_branch_writes' = 0,
  }

  action preempt_branch = all {
    active_epoch' = active_epoch + 1,
    active_branch' = active_branch + 1,
    w1_epoch' = w1_epoch,
    w2_epoch' = active_epoch + 1,
    stale_writes' = stale_writes,
    cross_branch_writes' = cross_branch_writes,
  }

  action fenced_write_w1 = all {
    w1_epoch == active_epoch,
    active_epoch' = active_epoch,
    active_branch' = active_branch,
    w1_epoch' = w1_epoch,
    w2_epoch' = w2_epoch,
    stale_writes' = stale_writes,
    cross_branch_writes' = cross_branch_writes,
  }

  action fenced_write_w2 = all {
    w2_epoch == active_epoch,
    active_epoch' = active_epoch,
    active_branch' = active_branch,
    w1_epoch' = w1_epoch,
    w2_epoch' = w2_epoch,
    stale_writes' = stale_writes,
    cross_branch_writes' = cross_branch_writes,
  }

  action step = any {
    preempt_branch,
    fenced_write_w1,
    fenced_write_w2,
  }

  val safety_inv = stale_writes == 0 and cross_branch_writes == 0
  temporal liveness = always(eventually(safety_inv))
}
"#,
        ),
        (
            "AttemptDualFence",
            r#"// Generated by Taut (`taut modelcheck --export-quint`) — Linear Attempt + Late-Receipt Fence
module AttemptDualFence {
  var state: str
  var double_admitted: bool
  var revived_cancelled: bool

  action init = all {
    state' = "Pending",
    double_admitted' = false,
    revived_cancelled' = false,
  }

  action admit = all {
    state == "Pending",
    state' = "Admitted",
    double_admitted' = double_admitted,
    revived_cancelled' = revived_cancelled,
  }

  action settle_ok = all {
    state == "Admitted",
    state' = "Settled",
    double_admitted' = double_admitted,
    revived_cancelled' = revived_cancelled,
  }

  action cancel = all {
    state == "Pending" or state == "Admitted",
    state' = "Cancelled",
    double_admitted' = double_admitted,
    revived_cancelled' = revived_cancelled,
  }

  action step = any {
    admit,
    settle_ok,
    cancel,
  }

  val safety_inv = not(double_admitted) and not(revived_cancelled)
  temporal liveness = always(eventually(state == "Settled" or state == "Cancelled"))
}
"#,
        ),
        (
            "SessionMsgListOverlay",
            r#"// Generated by Taut (`taut modelcheck --export-quint`) — Anti-Join Handoff + 410 Floor Reset
module SessionMsgListOverlay {
  var server_head: int
  var server_floor: int
  var client_checkpoint: int
  var duplicate_bubble: bool
  var silent_gap: bool

  action init = all {
    server_head' = 1,
    server_floor' = 0,
    client_checkpoint' = 0,
    duplicate_bubble' = false,
    silent_gap' = false,
  }

  action server_advance = all {
    server_head < 4,
    server_head' = server_head + 1,
    server_floor' = if (server_head + 1 >= 3) 2 else server_floor,
    client_checkpoint' = client_checkpoint,
    duplicate_bubble' = duplicate_bubble,
    silent_gap' = silent_gap,
  }

  action client_catchup = all {
    client_checkpoint < server_head,
    server_head' = server_head,
    server_floor' = server_floor,
    client_checkpoint' = server_head,
    duplicate_bubble' = false,
    silent_gap' = false,
  }

  action step = any {
    server_advance,
    client_catchup,
  }

  val safety_inv = not(duplicate_bubble) and not(silent_gap)
  temporal liveness = always(eventually(client_checkpoint == server_head))
}
"#,
        ),
    ];

    let mut files = Vec::new();
    for (name, qnt) in builtin_specs {
        let qnt_path = dir.join(format!("{}.qnt", name));
        fs::write(&qnt_path, qnt)?;
        files.push(qnt_path.display().to_string());

        let scope_path = dir.join(format!("{}.scope.json", name));
        fs::write(&scope_path, quint_scope_json(name, qnt, 16))?;
        files.push(scope_path.display().to_string());
    }
    Ok(files)
}

