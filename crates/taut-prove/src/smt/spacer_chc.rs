//! Native Z3 Spacer CHC (`(set-logic HORN)`) Automatic Loop Invariant Synthesis (`S2`).
//!
//! Encodes pure-scalar integer `while` loops as 3-clause Constrained Horn Clauses (CHC):
//!   1. Initiation:   `Init(x) => Inv(x)`
//!   2. Consecution:  `Inv(x) /\ Cond(x) /\ PathCond(x, f) => Inv(Next(x, f))`
//!   3. Safety/Post:  `Inv(x) /\ !Cond(x) => Post(x)` and `Inv(x) /\ Cond(x) => Safe(x)`
//!
//! **Zero-TCB Soundness Discipline**:
//! Spacer is treated strictly as an **untrusted invariant oracle**. Every synthesized `Expr`
//! returned by this module MUST be independently verified by Taut's own base-case and inductive-step
//! verifier (`L0Fast` / `FarkasUnsat` / `L1Smt`) before any downstream obligation may rely on it.

use super::effective_smt_random_seed;
use std::collections::BTreeMap;
#[cfg(not(target_arch = "wasm32"))]
use std::io::Write;
#[cfg(not(target_arch = "wasm32"))]
use std::process::{Command, Stdio};
use taut_syntax::{BinOp, Block, Expr, ExprKind, Span, UnOp};

/// Single symbolic execution path through a loop body.
#[derive(Debug, Clone)]
pub struct SpacerTransitionPath {
    /// Branch conditions along this path (in terms of pre-iteration state vars & `fresh_vars`).
    pub conds: Vec<Expr>,
    /// Next-state expressions indexed 1:1 with `SpacerLoopProblem::state_vars`.
    pub next_state: Vec<Expr>,
    /// Nondeterministic fresh integer variables introduced along this path.
    pub fresh_vars: Vec<String>,
}

/// Pure-scalar integer `while` loop CHC synthesis problem.
#[derive(Debug, Clone)]
pub struct SpacerLoopProblem {
    /// Ordered list of loop state variables (both mutated and loop-immutable scalar `Int`s).
    pub state_vars: Vec<String>,
    /// Entry premises holding on loop entry over `state_vars`.
    pub init_premises: Vec<Expr>,
    /// Loop continuation guard over `state_vars`.
    pub loop_cond: Expr,
    /// Symbolic transition paths through the loop body.
    pub paths: Vec<SpacerTransitionPath>,
    /// Post-loop goals required when `Inv(x) /\ !loop_cond(x)` holds.
    pub post_goals: Vec<Expr>,
    /// In-loop safety goals required when `Inv(x) /\ loop_cond(x)` holds.
    pub safety_goals: Vec<Expr>,
    /// Source span assigned to synthesized AST nodes.
    pub span: Span,
    /// Strict solver timeout in milliseconds (default: 1500 ms).
    pub timeout_ms: u32,
    /// Strict Z3 resource limit (default: 500_000).
    pub rlimit: u32,
}

impl Default for SpacerLoopProblem {
    fn default() -> Self {
        Self {
            state_vars: Vec::new(),
            init_premises: Vec::new(),
            loop_cond: Expr::new(ExprKind::Bool(true), Span::default()),
            paths: Vec::new(),
            post_goals: Vec::new(),
            safety_goals: Vec::new(),
            span: Span::default(),
            timeout_ms: 1500,
            rlimit: 500_000,
        }
    }
}

/// Outcome of an untrusted Z3 Spacer CHC invariant synthesis attempt.
#[derive(Debug, Clone, PartialEq)]
pub enum SpacerOutcome {
    /// Spacer found a candidate inductive invariant (split into top-level conjuncts).
    /// Caller MUST independently verify base case + inductive step!
    Synthesized(Vec<Expr>),
    /// CHC system is unsatisfiable (no inductive invariant can prove the goals -> likely buggy loop).
    Unsat,
    /// Timeout, unsupported construct, solver unavailable, or unparseable model (fail-closed).
    Unknown(String),
}

fn smt_chc_ident(name: &str) -> String {
    let mut out = String::with_capacity(name.len() + 4);
    out.push_str("v_");
    for ch in name.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    out
}

/// Encodes a pure scalar integer/boolean Taut expression into SMT-LIB2 LIA/NIA syntax
/// using the provided `var_map` (`taut_name -> smt_name`). Returns `None` on unsupported nodes.
pub fn encode_chc_expr(expr: &Expr, var_map: &BTreeMap<String, String>, depth: usize) -> Option<String> {
    if depth > 48 {
        return None;
    }
    match &expr.kind {
        ExprKind::Int(n) => {
            if *n < 0 {
                let mag = (*n as i128).unsigned_abs();
                Some(format!("(- {})", mag))
            } else {
                Some(n.to_string())
            }
        }
        ExprKind::Bool(b) => Some(if *b { "true" } else { "false" }.to_string()),
        ExprKind::Ident(s) => var_map.get(s).cloned(),
        ExprKind::Unary { op, expr: inner } => {
            let e = encode_chc_expr(inner, var_map, depth + 1)?;
            match op {
                UnOp::Neg => Some(format!("(- {})", e)),
                UnOp::Not => Some(format!("(not {})", e)),
                _ => None,
            }
        }
        ExprKind::Binary { op, left, right } => {
            let l = encode_chc_expr(left, var_map, depth + 1)?;
            let r = encode_chc_expr(right, var_map, depth + 1)?;
            let sym = match op {
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "div",
                BinOp::Mod => "mod",
                BinOp::Eq => "=",
                BinOp::Ne => "distinct",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::And => "and",
                BinOp::Or => "or",
                BinOp::Implies => "=>",
                _ => return None,
            };
            Some(format!("({} {} {})", sym, l, r))
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch: Some(eb),
        } if then_block.stmts.is_empty() => {
            let t = then_block.tail.as_deref()?;
            let e_tail = match &eb.kind {
                ExprKind::Block(b) if b.stmts.is_empty() => b.tail.as_deref()?,
                _ => eb.as_ref(),
            };
            let c_s = encode_chc_expr(cond, var_map, depth + 1)?;
            let t_s = encode_chc_expr(t, var_map, depth + 1)?;
            let e_s = encode_chc_expr(e_tail, var_map, depth + 1)?;
            Some(format!("(ite {} {} {})", c_s, t_s, e_s))
        }
        ExprKind::Block(b) if b.stmts.is_empty() => {
            let t = b.tail.as_deref()?;
            encode_chc_expr(t, var_map, depth + 1)
        }
        _ => None,
    }
}

fn smt_and(items: &[String]) -> String {
    match items.len() {
        0 => "true".to_string(),
        1 => items[0].clone(),
        _ => format!("(and {})", items.join(" ")),
    }
}

/// Builds the complete SMT-LIB2 `(set-logic HORN)` script for a `SpacerLoopProblem`.
pub fn build_horn_script(problem: &SpacerLoopProblem) -> Option<String> {
    if problem.state_vars.is_empty()
        || problem.state_vars.len() > 16
        || problem.paths.is_empty()
        || (problem.post_goals.is_empty() && problem.safety_goals.is_empty())
    {
        return None;
    }

    let mut base_map = BTreeMap::new();
    let mut smt_state_vars = Vec::with_capacity(problem.state_vars.len());
    for (idx, v) in problem.state_vars.iter().enumerate() {
        let sv = format!("{}_{}", smt_chc_ident(v), idx);
        base_map.insert(v.clone(), sv.clone());
        smt_state_vars.push(sv);
    }

    let cond_smt = encode_chc_expr(&problem.loop_cond, &base_map, 0)?;

    let mut init_smts = Vec::new();
    for p in &problem.init_premises {
        if let Some(s) = encode_chc_expr(p, &base_map, 0) {
            init_smts.push(s);
        }
    }

    let mut post_smts = Vec::new();
    for g in &problem.post_goals {
        if let Some(s) = encode_chc_expr(g, &base_map, 0) {
            post_smts.push(s);
        }
    }
    let mut safety_smts = Vec::new();
    for g in &problem.safety_goals {
        if let Some(s) = encode_chc_expr(g, &base_map, 0) {
            safety_smts.push(s);
        }
    }
    if post_smts.is_empty() && safety_smts.is_empty() {
        return None;
    }

    let seed = effective_smt_random_seed();
    let mut script = String::with_capacity(1024);
    script.push_str("(set-logic HORN)\n");
    script.push_str("(set-option :fp.engine spacer)\n");
    script.push_str(&format!("(set-option :timeout {})\n", problem.timeout_ms.max(100)));
    script.push_str(&format!("(set-option :rlimit {})\n", problem.rlimit.max(50_000)));
    script.push_str(&format!("(set-option :smt.random_seed {})\n", seed));
    script.push_str(&format!("(set-option :fp.spacer.random_seed {})\n", seed));

    // (declare-fun Inv (Int ... Int) Bool)
    let sorts = vec!["Int"; smt_state_vars.len()].join(" ");
    script.push_str(&format!("(declare-fun Inv ({}) Bool)\n", sorts));

    let binders = smt_state_vars
        .iter()
        .map(|sv| format!("({} Int)", sv))
        .collect::<Vec<_>>()
        .join(" ");
    let inv_app = format!("(Inv {})", smt_state_vars.join(" "));

    // Clause 1: Initiation  `Init(x) => Inv(x)`
    let init_lhs = smt_and(&init_smts);
    script.push_str(&format!(
        "(assert (forall ({}) (=> {} {})))\n",
        binders, init_lhs, inv_app
    ));

    // Clause 2: Consecution  `Inv(x) /\ Cond(x) /\ PathCond(x, f) => Inv(Next(x, f))`
    for path in &problem.paths {
        if path.next_state.len() != problem.state_vars.len() {
            return None;
        }
        let mut pmap = base_map.clone();
        let mut extra_binders = Vec::with_capacity(path.fresh_vars.len());
        for (fi, fv) in path.fresh_vars.iter().enumerate() {
            let sfv = format!("__sp_f_{}", fi);
            pmap.insert(fv.clone(), sfv.clone());
            extra_binders.push(format!("({} Int)", sfv));
        }
        let mut lhs_parts = vec![inv_app.clone(), cond_smt.clone()];
        for pc in &path.conds {
            if let Some(pcs) = encode_chc_expr(pc, &pmap, 0) {
                lhs_parts.push(pcs);
            }
        }
        let mut next_args = Vec::with_capacity(path.next_state.len());
        for ne in &path.next_state {
            next_args.push(encode_chc_expr(ne, &pmap, 0)?);
        }
        let all_binders = if extra_binders.is_empty() {
            binders.clone()
        } else {
            format!("{} {}", binders, extra_binders.join(" "))
        };
        script.push_str(&format!(
            "(assert (forall ({}) (=> {} (Inv {}))))\n",
            all_binders,
            smt_and(&lhs_parts),
            next_args.join(" ")
        ));
    }

    // Clause 3a: Post-loop goals  `Inv(x) /\ (not Cond(x)) => Post(x)`
    for post in &post_smts {
        script.push_str(&format!(
            "(assert (forall ({}) (=> (and {} (not {})) {})))\n",
            binders, inv_app, cond_smt, post
        ));
    }

    // Clause 3b: In-loop safety goals  `Inv(x) /\ Cond(x) => Safe(x)`
    for safe in &safety_smts {
        script.push_str(&format!(
            "(assert (forall ({}) (=> (and {} {}) {})))\n",
            binders, inv_app, cond_smt, safe
        ));
    }

    script.push_str("(check-sat)\n(get-model)\n");
    Some(script)
}

/// Runs Z3 Spacer on `problem` and parses the synthesized `Inv(...)` predicate into Taut AST `Expr`s.
pub fn synthesize_loop_invariant(problem: &SpacerLoopProblem) -> SpacerOutcome {
    let Some(script) = build_horn_script(problem) else {
        return SpacerOutcome::Unknown("loop not encodable as pure-scalar CHC".into());
    };
    #[cfg(target_arch = "wasm32")]
    {
        let _ = script;
        return SpacerOutcome::Unknown("Z3 Spacer unavailable on wasm32".into());
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let timeout_secs = ((problem.timeout_ms as u64).saturating_add(999) / 1000).clamp(1, 5);
        let mut child = match Command::new("z3")
            .args(["-in", "-smt2", &format!("-T:{}", timeout_secs)])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
        {
            Ok(c) => c,
            Err(e) => return SpacerOutcome::Unknown(format!("failed to spawn z3: {}", e)),
        };
        if let Some(mut stdin) = child.stdin.take() {
            if let Err(e) = stdin.write_all(script.as_bytes()) {
                let _ = child.kill();
                let _ = child.wait();
                return SpacerOutcome::Unknown(format!("z3 write failed: {}", e));
            }
        }
        let output = match child.wait_with_output() {
            Ok(o) => o,
            Err(e) => return SpacerOutcome::Unknown(format!("z3 wait failed: {}", e)),
        };
        let stdout = String::from_utf8_lossy(&output.stdout);
        let mut lines = stdout.lines().map(str::trim).filter(|l| !l.is_empty());
        let Some(first) = lines.next() else {
            return SpacerOutcome::Unknown("empty z3 Spacer output".into());
        };
        if first == "unsat" {
            return SpacerOutcome::Unsat;
        }
        if first != "sat" {
            return SpacerOutcome::Unknown(format!("z3 Spacer returned `{}`", first));
        }
        let rest: String = lines.collect::<Vec<_>>().join("\n");
        if rest.contains("(error ") {
            return SpacerOutcome::Unknown("z3 Spacer emitted model error".into());
        }
        match parse_spacer_inv_model(&rest, &problem.state_vars, problem.span) {
            Some(invs) if !invs.is_empty() => SpacerOutcome::Synthesized(invs),
            _ => SpacerOutcome::Unknown("could not decode Spacer `Inv` model into Taut AST".into()),
        }
    }
}

// =========================================================================
// S-Expression Parser & SMT-LIB2 -> Taut AST Decoder
// =========================================================================

#[derive(Debug, Clone)]
enum Sexp {
    Atom(String),
    List(Vec<Sexp>),
}

fn tokenize_sexp(input: &str) -> Vec<String> {
    let bytes = input.as_bytes();
    let n = bytes.len();
    let mut i = 0;
    let mut toks = Vec::new();
    while i < n {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if b == b';' {
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'(' || b == b')' {
            toks.push((b as char).to_string());
            i += 1;
            continue;
        }
        if b == b'|' {
            let start = i + 1;
            i += 1;
            while i < n && bytes[i] != b'|' {
                i += 1;
            }
            let end = i;
            if i < n {
                i += 1;
            }
            toks.push(input[start..end].to_string());
            continue;
        }
        let start = i;
        while i < n && !bytes[i].is_ascii_whitespace() && bytes[i] != b'(' && bytes[i] != b')' {
            i += 1;
        }
        toks.push(input[start..i].to_string());
    }
    toks
}

fn parse_sexp_at(toks: &[String], pos: &mut usize, depth: usize) -> Option<Sexp> {
    if depth > 96 || *pos >= toks.len() {
        return None;
    }
    let t = &toks[*pos];
    if t == "(" {
        *pos += 1;
        let mut items = Vec::new();
        while *pos < toks.len() && toks[*pos] != ")" {
            items.push(parse_sexp_at(toks, pos, depth + 1)?);
        }
        if *pos >= toks.len() || toks[*pos] != ")" {
            return None;
        }
        *pos += 1;
        Some(Sexp::List(items))
    } else if t == ")" {
        None
    } else {
        *pos += 1;
        Some(Sexp::Atom(t.clone()))
    }
}

fn find_define_fun_inv(sexp: &Sexp) -> Option<(Vec<String>, &Sexp)> {
    let Sexp::List(items) = sexp else {
        return None;
    };
    if items.len() == 5
        && matches!(&items[0], Sexp::Atom(kw) if kw == "define-fun")
        && matches!(&items[1], Sexp::Atom(nm) if nm == "Inv")
        && matches!(&items[3], Sexp::Atom(ret) if ret == "Bool")
    {
        let Sexp::List(param_list) = &items[2] else {
            return None;
        };
        let mut pnames = Vec::with_capacity(param_list.len());
        for p in param_list {
            let Sexp::List(pair) = p else { return None };
            if pair.len() != 2 {
                return None;
            }
            let Sexp::Atom(pname) = &pair[0] else {
                return None;
            };
            pnames.push(pname.clone());
        }
        return Some((pnames, &items[4]));
    }
    for sub in items {
        if let Some(found) = find_define_fun_inv(sub) {
            return Some(found);
        }
    }
    None
}

fn mk_bin(op: BinOp, left: Expr, right: Expr, sp: Span) -> Expr {
    Expr::new(
        ExprKind::Binary {
            op,
            left: Box::new(left),
            right: Box::new(right),
        },
        sp,
    )
}

fn mk_neg(inner: Expr, sp: Span) -> Expr {
    if let ExprKind::Int(n) = inner.kind
        && let Some(neg) = n.checked_neg()
    {
        return Expr::new(ExprKind::Int(neg), sp);
    }
    Expr::new(
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: Box::new(inner),
        },
        sp,
    )
}

fn mk_not_simplified(inner: Expr, sp: Span) -> Expr {
    match inner.kind {
        ExprKind::Bool(b) => Expr::new(ExprKind::Bool(!b), sp),
        ExprKind::Unary {
            op: UnOp::Not,
            expr: dbl,
        } => *dbl,
        ExprKind::Binary { op, left, right } => {
            let flipped = match op {
                BinOp::Lt => Some(BinOp::Ge),
                BinOp::Le => Some(BinOp::Gt),
                BinOp::Gt => Some(BinOp::Le),
                BinOp::Ge => Some(BinOp::Lt),
                BinOp::Eq => Some(BinOp::Ne),
                BinOp::Ne => Some(BinOp::Eq),
                _ => None,
            };
            if let Some(fop) = flipped {
                Expr::new(ExprKind::Binary { op: fop, left, right }, sp)
            } else {
                Expr::new(
                    ExprKind::Unary {
                        op: UnOp::Not,
                        expr: Box::new(Expr::new(ExprKind::Binary { op, left, right }, sp)),
                    },
                    sp,
                )
            }
        }
        other => Expr::new(
            ExprKind::Unary {
                op: UnOp::Not,
                expr: Box::new(Expr::new(other, sp)),
            },
            sp,
        ),
    }
}

fn decode_sexp_to_expr(
    sexp: &Sexp,
    param_map: &BTreeMap<String, String>,
    lets: &BTreeMap<String, Expr>,
    sp: Span,
    depth: usize,
) -> Option<Expr> {
    if depth > 64 {
        return None;
    }
    match sexp {
        Sexp::Atom(a) => {
            if a == "true" {
                return Some(Expr::new(ExprKind::Bool(true), sp));
            }
            if a == "false" {
                return Some(Expr::new(ExprKind::Bool(false), sp));
            }
            if let Ok(n) = a.parse::<i64>() {
                return Some(Expr::new(ExprKind::Int(n), sp));
            }
            if let Some(bound) = lets.get(a) {
                return Some(bound.clone());
            }
            if let Some(taut_var) = param_map.get(a) {
                return Some(Expr::new(ExprKind::Ident(taut_var.clone()), sp));
            }
            None
        }
        Sexp::List(items) => {
            let Sexp::Atom(head) = items.first()? else {
                return None;
            };
            match head.as_str() {
                "let" => {
                    if items.len() != 3 {
                        return None;
                    }
                    let Sexp::List(bindings) = &items[1] else {
                        return None;
                    };
                    let mut next_lets = lets.clone();
                    for b in bindings {
                        let Sexp::List(pair) = b else { return None };
                        if pair.len() != 2 {
                            return None;
                        }
                        let Sexp::Atom(bname) = &pair[0] else {
                            return None;
                        };
                        let bval = decode_sexp_to_expr(&pair[1], param_map, lets, sp, depth + 1)?;
                        next_lets.insert(bname.clone(), bval);
                    }
                    decode_sexp_to_expr(&items[2], param_map, &next_lets, sp, depth + 1)
                }
                "not" if items.len() == 2 => {
                    let inner = decode_sexp_to_expr(&items[1], param_map, lets, sp, depth + 1)?;
                    Some(mk_not_simplified(inner, sp))
                }
                "-" if items.len() == 2 => {
                    let inner = decode_sexp_to_expr(&items[1], param_map, lets, sp, depth + 1)?;
                    Some(mk_neg(inner, sp))
                }
                "-" if items.len() >= 3 => {
                    let mut acc = decode_sexp_to_expr(&items[1], param_map, lets, sp, depth + 1)?;
                    for it in &items[2..] {
                        let rhs = decode_sexp_to_expr(it, param_map, lets, sp, depth + 1)?;
                        acc = mk_bin(BinOp::Sub, acc, rhs, sp);
                    }
                    Some(acc)
                }
                "+" if items.len() >= 2 => {
                    let mut acc = decode_sexp_to_expr(&items[1], param_map, lets, sp, depth + 1)?;
                    for it in &items[2..] {
                        let rhs = decode_sexp_to_expr(it, param_map, lets, sp, depth + 1)?;
                        // Turn `acc + (-x)` into `acc - x` for cleaner L0/RREF compatibility.
                        if let ExprKind::Unary {
                            op: UnOp::Neg,
                            expr: pos_rhs,
                        } = rhs.kind
                        {
                            acc = mk_bin(BinOp::Sub, acc, *pos_rhs, sp);
                        } else if let ExprKind::Int(n) = rhs.kind
                            && n < 0
                            && let Some(pos) = n.checked_neg()
                        {
                            acc = mk_bin(BinOp::Sub, acc, Expr::new(ExprKind::Int(pos), sp), sp);
                        } else {
                            acc = mk_bin(BinOp::Add, acc, rhs, sp);
                        }
                    }
                    Some(acc)
                }
                "*" if items.len() >= 2 => {
                    let mut acc = decode_sexp_to_expr(&items[1], param_map, lets, sp, depth + 1)?;
                    for it in &items[2..] {
                        let rhs = decode_sexp_to_expr(it, param_map, lets, sp, depth + 1)?;
                        if matches!(acc.kind, ExprKind::Int(-1)) {
                            acc = mk_neg(rhs, sp);
                        } else if matches!(rhs.kind, ExprKind::Int(-1)) {
                            acc = mk_neg(acc, sp);
                        } else if matches!(acc.kind, ExprKind::Int(1)) {
                            acc = rhs;
                        } else if matches!(rhs.kind, ExprKind::Int(1)) {
                            // keep acc
                        } else {
                            acc = mk_bin(BinOp::Mul, acc, rhs, sp);
                        }
                    }
                    Some(acc)
                }
                "div" if items.len() == 3 => {
                    let l = decode_sexp_to_expr(&items[1], param_map, lets, sp, depth + 1)?;
                    let r = decode_sexp_to_expr(&items[2], param_map, lets, sp, depth + 1)?;
                    Some(mk_bin(BinOp::Div, l, r, sp))
                }
                "mod" if items.len() == 3 => {
                    let l = decode_sexp_to_expr(&items[1], param_map, lets, sp, depth + 1)?;
                    let r = decode_sexp_to_expr(&items[2], param_map, lets, sp, depth + 1)?;
                    Some(mk_bin(BinOp::Mod, l, r, sp))
                }
                "and" => {
                    if items.len() == 1 {
                        return Some(Expr::new(ExprKind::Bool(true), sp));
                    }
                    let mut acc = decode_sexp_to_expr(&items[1], param_map, lets, sp, depth + 1)?;
                    for it in &items[2..] {
                        let rhs = decode_sexp_to_expr(it, param_map, lets, sp, depth + 1)?;
                        acc = mk_bin(BinOp::And, acc, rhs, sp);
                    }
                    Some(acc)
                }
                "or" => {
                    if items.len() == 1 {
                        return Some(Expr::new(ExprKind::Bool(false), sp));
                    }
                    let mut acc = decode_sexp_to_expr(&items[1], param_map, lets, sp, depth + 1)?;
                    for it in &items[2..] {
                        let rhs = decode_sexp_to_expr(it, param_map, lets, sp, depth + 1)?;
                        acc = mk_bin(BinOp::Or, acc, rhs, sp);
                    }
                    Some(acc)
                }
                "=>" if items.len() == 3 => {
                    let l = decode_sexp_to_expr(&items[1], param_map, lets, sp, depth + 1)?;
                    let r = decode_sexp_to_expr(&items[2], param_map, lets, sp, depth + 1)?;
                    Some(mk_bin(BinOp::Implies, l, r, sp))
                }
                "=" | "distinct" | "<" | "<=" | ">" | ">=" if items.len() == 3 => {
                    let l = decode_sexp_to_expr(&items[1], param_map, lets, sp, depth + 1)?;
                    let r = decode_sexp_to_expr(&items[2], param_map, lets, sp, depth + 1)?;
                    let op = match head.as_str() {
                        "=" => BinOp::Eq,
                        "distinct" => BinOp::Ne,
                        "<" => BinOp::Lt,
                        "<=" => BinOp::Le,
                        ">" => BinOp::Gt,
                        ">=" => BinOp::Ge,
                        _ => unreachable!(),
                    };
                    Some(mk_bin(op, l, r, sp))
                }
                "ite" if items.len() == 4 => {
                    let c = decode_sexp_to_expr(&items[1], param_map, lets, sp, depth + 1)?;
                    let t = decode_sexp_to_expr(&items[2], param_map, lets, sp, depth + 1)?;
                    let e = decode_sexp_to_expr(&items[3], param_map, lets, sp, depth + 1)?;
                    Some(Expr::new(
                        ExprKind::If {
                            cond: Box::new(c),
                            then_block: Block {
                                stmts: Vec::new(),
                                tail: Some(Box::new(t)),
                                span: sp,
                            },
                            else_branch: Some(Box::new(e)),
                        },
                        sp,
                    ))
                }
                _ => None,
            }
        }
    }
}

fn flatten_conjuncts(expr: Expr, out: &mut Vec<Expr>) {
    match expr.kind {
        ExprKind::Bool(true) => {}
        ExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            flatten_conjuncts(*left, out);
            flatten_conjuncts(*right, out);
        }
        other => out.push(Expr {
            kind: other,
            span: expr.span,
            id: expr.id,
        }),
    }
}

/// Parses Z3 Spacer's `(get-model)` output for `(define-fun Inv (...) Bool <body...>)`
/// back into a list of conjunct Taut `Expr` predicates over `state_vars`.
pub fn parse_spacer_inv_model(model_text: &str, state_vars: &[String], sp: Span) -> Option<Vec<Expr>> {
    let toks = tokenize_sexp(model_text);
    if toks.is_empty() {
        return None;
    }
    let mut pos = 0;
    let mut roots = Vec::new();
    while pos < toks.len() {
        roots.push(parse_sexp_at(&toks, &mut pos, 0)?);
    }
    let mut found = None;
    for r in &roots {
        if let Some(f) = find_define_fun_inv(r) {
            found = Some(f);
            break;
        }
    }
    let (pnames, body) = found?;
    if pnames.len() != state_vars.len() {
        return None;
    }
    let mut param_map = BTreeMap::new();
    for (pn, sv) in pnames.into_iter().zip(state_vars.iter()) {
        param_map.insert(pn, sv.clone());
    }
    let expr = decode_sexp_to_expr(body, &param_map, &BTreeMap::new(), sp, 0)?;
    let mut out = Vec::new();
    flatten_conjuncts(expr, &mut out);
    if out.is_empty() {
        return None;
    }
    // Cap synthesized conjunct count for predictability.
    if out.len() > 24 {
        return None;
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn id(name: &str) -> Expr {
        Expr::new(ExprKind::Ident(name.into()), Span::default())
    }
    fn int(v: i64) -> Expr {
        Expr::new(ExprKind::Int(v), Span::default())
    }
    fn bin(op: BinOp, l: Expr, r: Expr) -> Expr {
        mk_bin(op, l, r, Span::default())
    }

    #[test]
    fn parse_spacer_model_with_let_and_negated_ineq() {
        let model = r#"
(
  (define-fun Inv ((x!0 Int) (x!1 Int) (x!2 Int)) Bool
    (let ((a!1 (not (<= (+ (* 2 x!0) (* (- 1) x!1)) (- 1))))
          (a!2 (not (>= (+ x!1 (* (- 2) x!2)) 1)))
          (a!3 (not (>= (+ (* 2 x!0) (* (- 1) x!1)) 1))))
      (and a!1 a!2 a!3)))
)
"#;
        let vars = vec!["i".into(), "s".into(), "n".into()];
        let invs = parse_spacer_inv_model(model, &vars, Span::default()).expect("parse model");
        assert_eq!(invs.len(), 3);
    }

    #[test]
    fn spacer_synthesizes_safe_loop_and_rejects_buggy_loop() {
        // Safe: var i = 0; var s = 0; while i < n { s += 2; i += 1 }; post: s == 2 * n
        let safe_prob = SpacerLoopProblem {
            state_vars: vec!["i".into(), "s".into(), "n".into()],
            init_premises: vec![
                bin(BinOp::Eq, id("i"), int(0)),
                bin(BinOp::Eq, id("s"), int(0)),
                bin(BinOp::Ge, id("n"), int(0)),
            ],
            loop_cond: bin(BinOp::Lt, id("i"), id("n")),
            paths: vec![SpacerTransitionPath {
                conds: Vec::new(),
                next_state: vec![
                    bin(BinOp::Add, id("i"), int(1)),
                    bin(BinOp::Add, id("s"), int(2)),
                    id("n"),
                ],
                fresh_vars: Vec::new(),
            }],
            post_goals: vec![bin(BinOp::Eq, id("s"), bin(BinOp::Mul, int(2), id("n")))],
            safety_goals: Vec::new(),
            span: Span::default(),
            timeout_ms: 1500,
            rlimit: 500_000,
        };
        match synthesize_loop_invariant(&safe_prob) {
            SpacerOutcome::Synthesized(invs) => assert!(!invs.is_empty()),
            other => panic!("expected Spacer to synthesize safe invariant, got {:?}", other),
        }

        // Buggy: s += 2 but post requires s == 3 * n (off-by-factor bug) -> MUST be Unsat!
        let mut buggy_prob = safe_prob;
        buggy_prob.post_goals = vec![bin(BinOp::Eq, id("s"), bin(BinOp::Mul, int(3), id("n")))];
        match synthesize_loop_invariant(&buggy_prob) {
            SpacerOutcome::Unsat => {}
            other => panic!("expected Unsat for buggy loop, got {:?}", other),
        }
    }
}
