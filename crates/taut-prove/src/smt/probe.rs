//! Zero-Z3, 100%-sound concrete counterexample probe for pure Int/Bool SMT queries.
//!
//! Runs before Z3 (and natively inside browser WASM where Z3 is unavailable) to instantly
//! refute obviously invalid obligations such as `remaining(used Int) Percent { 100 - used }`
//! with a concrete counterexample (`used = -1`) in `< 0.05 ms`.
//!
//! **Soundness Invariant (`WrongFalse == 0`)**:
//! A counterexample is returned ONLY if:
//! 1. EVERY premise in `q.premises` AND `q.goal` parses cleanly into the closed pure SMT-LIB2
//!    `Int`/`Bool` fragment (zero opaque/uninterpreted functions, ADTs, arrays, floats, bitvecs,
//!    strings, or quantifiers — any unrecognized symbol causes an immediate `None` bail-out).
//! 2. EVERY variable referenced in ANY premise or `q.goal` has sort `Int` or `Bool` and satisfies
//!    all implicit bounds (`0 <= __len__* <= i64::MAX`, `0 <= uint64_vars <= i64::MAX`, and
//!    `i64::MIN <= Int <= i64::MAX`).
//! 3. Under exact mathematical `i128` arithmetic (with SMT-LIB2 Euclidean `div`/`mod` and
//!    checked overflow/div-by-0 bail-out), EVERY premise evaluates to `true` AND `q.goal`
//!    evaluates to `false`.

use super::{SmtQuery, SmtSort, smt_ident};
use std::collections::{BTreeMap, BTreeSet};

const MAX_PARSE_DEPTH: usize = 64;
const MAX_TOTAL_EVALS: usize = 128;
const MAX_EXTRACTED_CONSTS: usize = 16;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ProbeOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Abs,
    Eq,
    Distinct,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Not,
    Implies,
    Xor,
    Ite,
}

#[derive(Debug, Clone)]
enum ProbeExpr {
    Int(i128),
    Bool(bool),
    Var(String),
    App(ProbeOp, Vec<ProbeExpr>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ProbeVal {
    Int(i128),
    Bool(bool),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok<'a> {
    LParen,
    RParen,
    Atom(&'a str),
}

fn tokenize_sexpr(input: &str) -> Option<Vec<Tok<'_>>> {
    let bytes = input.as_bytes();
    let mut i = 0;
    let mut out = Vec::new();
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if b == b';' || b == b'"' {
            // Comments or string literals are outside our pure Int/Bool fragment.
            return None;
        }
        if b == b'(' {
            out.push(Tok::LParen);
            i += 1;
            continue;
        }
        if b == b')' {
            out.push(Tok::RParen);
            i += 1;
            continue;
        }
        if b == b'|' {
            let start = i;
            i += 1;
            while i < bytes.len() && bytes[i] != b'|' {
                if bytes[i] == b'\\' {
                    return None;
                }
                i += 1;
            }
            if i >= bytes.len() {
                return None;
            }
            i += 1;
            out.push(Tok::Atom(&input[start..i]));
            continue;
        }
        let start = i;
        while i < bytes.len()
            && !bytes[i].is_ascii_whitespace()
            && bytes[i] != b'('
            && bytes[i] != b')'
            && bytes[i] != b'"'
            && bytes[i] != b';'
        {
            i += 1;
        }
        out.push(Tok::Atom(&input[start..i]));
    }
    Some(out)
}

fn parse_op(head: &str) -> Option<ProbeOp> {
    match head {
        "+" => Some(ProbeOp::Add),
        "-" => Some(ProbeOp::Sub),
        "*" => Some(ProbeOp::Mul),
        "div" => Some(ProbeOp::Div),
        "mod" => Some(ProbeOp::Mod),
        "abs" => Some(ProbeOp::Abs),
        "=" => Some(ProbeOp::Eq),
        "distinct" => Some(ProbeOp::Distinct),
        "<" => Some(ProbeOp::Lt),
        "<=" => Some(ProbeOp::Le),
        ">" => Some(ProbeOp::Gt),
        ">=" => Some(ProbeOp::Ge),
        "and" => Some(ProbeOp::And),
        "or" => Some(ProbeOp::Or),
        "not" => Some(ProbeOp::Not),
        "=>" => Some(ProbeOp::Implies),
        "xor" => Some(ProbeOp::Xor),
        "ite" => Some(ProbeOp::Ite),
        _ => None,
    }
}

fn parse_atom(atom: &str) -> Option<ProbeExpr> {
    if atom == "true" {
        return Some(ProbeExpr::Bool(true));
    }
    if atom == "false" {
        return Some(ProbeExpr::Bool(false));
    }
    if atom.starts_with('#')
        || (atom.contains('.')
            && atom
                .bytes()
                .all(|b| b.is_ascii_digit() || b == b'.' || b == b'-'))
    {
        // Bitvector or floating-point literal -> bail out.
        return None;
    }
    if atom
        .strip_prefix('-')
        .unwrap_or(atom)
        .bytes()
        .all(|b| b.is_ascii_digit())
        && atom != "-"
    {
        return atom.parse::<i128>().ok().map(ProbeExpr::Int);
    }
    if matches!(atom, "forall" | "exists" | "let" | "_" | "!" | "as") {
        return None;
    }
    Some(ProbeExpr::Var(atom.to_string()))
}

fn parse_node(toks: &[Tok<'_>], pos: &mut usize, depth: usize) -> Option<ProbeExpr> {
    if depth > MAX_PARSE_DEPTH || *pos >= toks.len() {
        return None;
    }
    match toks[*pos] {
        Tok::Atom(a) => {
            *pos += 1;
            parse_atom(a)
        }
        Tok::LParen => {
            *pos += 1;
            let Tok::Atom(head) = *toks.get(*pos)? else {
                return None;
            };
            let op = parse_op(head)?;
            *pos += 1;
            let mut args = Vec::new();
            while *pos < toks.len() && toks[*pos] != Tok::RParen {
                args.push(parse_node(toks, pos, depth + 1)?);
            }
            if toks.get(*pos) != Some(&Tok::RParen) {
                return None;
            }
            *pos += 1;
            // Fold unary negative integer literal `(- 42)` -> `Int(-42)` for clean bound extraction.
            if op == ProbeOp::Sub && args.len() == 1
                && let ProbeExpr::Int(v) = args[0]
            {
                return v.checked_neg().map(ProbeExpr::Int);
            }
            Some(ProbeExpr::App(op, args))
        }
        Tok::RParen => None,
    }
}

fn parse_sexpr(input: &str) -> Option<ProbeExpr> {
    let toks = tokenize_sexpr(input)?;
    if toks.is_empty() {
        return None;
    }
    let mut pos = 0;
    let expr = parse_node(&toks, &mut pos, 0)?;
    if pos != toks.len() {
        return None;
    }
    Some(expr)
}

fn collect_vars_and_consts(
    expr: &ProbeExpr,
    vars: &mut BTreeSet<String>,
    consts: &mut Vec<i128>,
) {
    match expr {
        ProbeExpr::Int(v) => {
            if consts.len() < MAX_EXTRACTED_CONSTS && !consts.contains(v) {
                consts.push(*v);
            }
        }
        ProbeExpr::Bool(_) => {}
        ProbeExpr::Var(v) => {
            vars.insert(v.clone());
        }
        ProbeExpr::App(_, args) => {
            for a in args {
                collect_vars_and_consts(a, vars, consts);
            }
        }
    }
}

fn flatten_and<'a>(expr: &'a ProbeExpr, out: &mut Vec<&'a ProbeExpr>) {
    if let ProbeExpr::App(ProbeOp::And, args) = expr {
        for a in args {
            flatten_and(a, out);
        }
    } else {
        out.push(expr);
    }
}

fn expr_mentions_var(expr: &ProbeExpr, target: &str) -> bool {
    match expr {
        ProbeExpr::Var(v) => v == target,
        ProbeExpr::App(_, args) => args.iter().any(|a| expr_mentions_var(a, target)),
        _ => false,
    }
}

fn collect_expr_vars(expr: &ProbeExpr, out: &mut BTreeSet<String>) {
    match expr {
        ProbeExpr::Var(v) => {
            out.insert(v.clone());
        }
        ProbeExpr::App(_, args) => {
            for a in args {
                collect_expr_vars(a, out);
            }
        }
        _ => {}
    }
}

fn is_internal_sym(sym: &str) -> bool {
    sym.starts_with("__") || sym == "result"
}

fn would_create_cycle(
    candidate_var: &str,
    rhs: &ProbeExpr,
    defs: &BTreeMap<String, ProbeExpr>,
) -> bool {
    let mut stack = Vec::new();
    let mut visited = BTreeSet::new();
    let mut rhs_vars = BTreeSet::new();
    collect_expr_vars(rhs, &mut rhs_vars);
    for v in rhs_vars {
        stack.push(v);
    }
    while let Some(cur) = stack.pop() {
        if cur == candidate_var {
            return true;
        }
        if !visited.insert(cur.clone()) {
            continue;
        }
        if let Some(def_rhs) = defs.get(&cur) {
            let mut next_vars = BTreeSet::new();
            collect_expr_vars(def_rhs, &mut next_vars);
            for nv in next_vars {
                stack.push(nv);
            }
        }
    }
    false
}

fn topo_sort_defs(defs: &BTreeMap<String, ProbeExpr>) -> Vec<(String, ProbeExpr)> {
    fn visit(
        v: &str,
        defs: &BTreeMap<String, ProbeExpr>,
        visited: &mut BTreeSet<String>,
        out: &mut Vec<(String, ProbeExpr)>,
    ) {
        if !visited.insert(v.to_string()) {
            return;
        }
        if let Some(rhs) = defs.get(v) {
            let mut deps = BTreeSet::new();
            collect_expr_vars(rhs, &mut deps);
            for d in deps {
                if defs.contains_key(&d) {
                    visit(&d, defs, visited, out);
                }
            }
            out.push((v.to_string(), rhs.clone()));
        }
    }
    let mut visited = BTreeSet::new();
    let mut out = Vec::with_capacity(defs.len());
    for k in defs.keys() {
        visit(k, defs, &mut visited, &mut out);
    }
    out
}

fn tighten_bounds_from_conjunct(
    expr: &ProbeExpr,
    bounds: &mut BTreeMap<String, (i128, i128)>,
) {
    let mut apply_cmp = |op: ProbeOp, lhs: &ProbeExpr, rhs: &ProbeExpr| {
        match (lhs, rhs) {
            (ProbeExpr::Var(v), ProbeExpr::Int(c)) => {
                if let Some((lo, hi)) = bounds.get_mut(v) {
                    match op {
                        ProbeOp::Eq => {
                            *lo = (*lo).max(*c);
                            *hi = (*hi).min(*c);
                        }
                        ProbeOp::Ge => *lo = (*lo).max(*c),
                        ProbeOp::Gt => *lo = (*lo).max(c.saturating_add(1)),
                        ProbeOp::Le => *hi = (*hi).min(*c),
                        ProbeOp::Lt => *hi = (*hi).min(c.saturating_sub(1)),
                        _ => {}
                    }
                }
            }
            (ProbeExpr::Int(c), ProbeExpr::Var(v)) => {
                if let Some((lo, hi)) = bounds.get_mut(v) {
                    match op {
                        ProbeOp::Eq => {
                            *lo = (*lo).max(*c);
                            *hi = (*hi).min(*c);
                        }
                        ProbeOp::Le => *lo = (*lo).max(*c),
                        ProbeOp::Lt => *lo = (*lo).max(c.saturating_add(1)),
                        ProbeOp::Ge => *hi = (*hi).min(*c),
                        ProbeOp::Gt => *hi = (*hi).min(c.saturating_sub(1)),
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    };

    match expr {
        ProbeExpr::App(op @ (ProbeOp::Eq | ProbeOp::Lt | ProbeOp::Le | ProbeOp::Gt | ProbeOp::Ge), args)
            if args.len() == 2 =>
        {
            apply_cmp(*op, &args[0], &args[1]);
        }
        ProbeExpr::App(ProbeOp::Not, args) if args.len() == 1 => {
            if let ProbeExpr::App(inner_op, iargs) = &args[0]
                && iargs.len() == 2
            {
                let flipped = match inner_op {
                    ProbeOp::Lt => Some(ProbeOp::Ge),
                    ProbeOp::Le => Some(ProbeOp::Gt),
                    ProbeOp::Gt => Some(ProbeOp::Le),
                    ProbeOp::Ge => Some(ProbeOp::Lt),
                    _ => None,
                };
                if let Some(fop) = flipped {
                    apply_cmp(fop, &iargs[0], &iargs[1]);
                }
            }
        }
        _ => {}
    }
}

fn eval_expr(expr: &ProbeExpr, env: &BTreeMap<String, ProbeVal>) -> Option<ProbeVal> {
    match expr {
        ProbeExpr::Int(v) => Some(ProbeVal::Int(*v)),
        ProbeExpr::Bool(b) => Some(ProbeVal::Bool(*b)),
        ProbeExpr::Var(v) => env.get(v).copied(),
        ProbeExpr::App(op, args) => match op {
            ProbeOp::Add => {
                let mut acc: i128 = 0;
                for a in args {
                    let ProbeVal::Int(v) = eval_expr(a, env)? else {
                        return None;
                    };
                    acc = acc.checked_add(v)?;
                }
                Some(ProbeVal::Int(acc))
            }
            ProbeOp::Sub => {
                if args.is_empty() {
                    return None;
                }
                let ProbeVal::Int(first) = eval_expr(&args[0], env)? else {
                    return None;
                };
                if args.len() == 1 {
                    return first.checked_neg().map(ProbeVal::Int);
                }
                let mut acc = first;
                for a in &args[1..] {
                    let ProbeVal::Int(v) = eval_expr(a, env)? else {
                        return None;
                    };
                    acc = acc.checked_sub(v)?;
                }
                Some(ProbeVal::Int(acc))
            }
            ProbeOp::Mul => {
                let mut acc: i128 = 1;
                for a in args {
                    let ProbeVal::Int(v) = eval_expr(a, env)? else {
                        return None;
                    };
                    acc = acc.checked_mul(v)?;
                }
                Some(ProbeVal::Int(acc))
            }
            ProbeOp::Div => {
                if args.len() != 2 {
                    return None;
                }
                let ProbeVal::Int(a) = eval_expr(&args[0], env)? else {
                    return None;
                };
                let ProbeVal::Int(b) = eval_expr(&args[1], env)? else {
                    return None;
                };
                if b == 0 {
                    return None;
                }
                a.checked_div_euclid(b).map(ProbeVal::Int)
            }
            ProbeOp::Mod => {
                if args.len() != 2 {
                    return None;
                }
                let ProbeVal::Int(a) = eval_expr(&args[0], env)? else {
                    return None;
                };
                let ProbeVal::Int(b) = eval_expr(&args[1], env)? else {
                    return None;
                };
                if b == 0 {
                    return None;
                }
                a.checked_rem_euclid(b).map(ProbeVal::Int)
            }
            ProbeOp::Abs => {
                if args.len() != 1 {
                    return None;
                }
                let ProbeVal::Int(a) = eval_expr(&args[0], env)? else {
                    return None;
                };
                a.checked_abs().map(ProbeVal::Int)
            }
            ProbeOp::Eq => {
                if args.len() < 2 {
                    return None;
                }
                let first = eval_expr(&args[0], env)?;
                let disc = std::mem::discriminant(&first);
                for a in &args[1..] {
                    let cur = eval_expr(a, env)?;
                    if std::mem::discriminant(&cur) != disc {
                        return None;
                    }
                    if cur != first {
                        return Some(ProbeVal::Bool(false));
                    }
                }
                Some(ProbeVal::Bool(true))
            }
            ProbeOp::Distinct => {
                let mut vals: Vec<ProbeVal> = Vec::with_capacity(args.len());
                for a in args {
                    let v = eval_expr(a, env)?;
                    if let Some(first) = vals.first()
                        && std::mem::discriminant(&v) != std::mem::discriminant(first)
                    {
                        return None;
                    }
                    if vals.contains(&v) {
                        return Some(ProbeVal::Bool(false));
                    }
                    vals.push(v);
                }
                Some(ProbeVal::Bool(true))
            }
            ProbeOp::Lt | ProbeOp::Le | ProbeOp::Gt | ProbeOp::Ge => {
                if args.len() < 2 {
                    return None;
                }
                let mut prev = match eval_expr(&args[0], env)? {
                    ProbeVal::Int(v) => v,
                    _ => return None,
                };
                for a in &args[1..] {
                    let ProbeVal::Int(cur) = eval_expr(a, env)? else {
                        return None;
                    };
                    let ok = match op {
                        ProbeOp::Lt => prev < cur,
                        ProbeOp::Le => prev <= cur,
                        ProbeOp::Gt => prev > cur,
                        ProbeOp::Ge => prev >= cur,
                        _ => unreachable!(),
                    };
                    if !ok {
                        return Some(ProbeVal::Bool(false));
                    }
                    prev = cur;
                }
                Some(ProbeVal::Bool(true))
            }
            ProbeOp::And => {
                for a in args {
                    match eval_expr(a, env)? {
                        ProbeVal::Bool(false) => return Some(ProbeVal::Bool(false)),
                        ProbeVal::Bool(true) => {}
                        _ => return None,
                    }
                }
                Some(ProbeVal::Bool(true))
            }
            ProbeOp::Or => {
                for a in args {
                    match eval_expr(a, env)? {
                        ProbeVal::Bool(true) => return Some(ProbeVal::Bool(true)),
                        ProbeVal::Bool(false) => {}
                        _ => return None,
                    }
                }
                Some(ProbeVal::Bool(false))
            }
            ProbeOp::Not => {
                if args.len() != 1 {
                    return None;
                }
                match eval_expr(&args[0], env)? {
                    ProbeVal::Bool(b) => Some(ProbeVal::Bool(!b)),
                    _ => None,
                }
            }
            ProbeOp::Implies => {
                if args.len() < 2 {
                    return None;
                }
                // Right-associative in SMT-LIB2: `(=> a b c)` is `a => (b => c)`.
                // Short-circuit any false antecedent left-to-right so guarded `div`/`mod`
                // premises like `(=> (not (= b 0)) (> (div a b) 0))` evaluate safely.
                for a in &args[..args.len() - 1] {
                    match eval_expr(a, env)? {
                        ProbeVal::Bool(false) => return Some(ProbeVal::Bool(true)),
                        ProbeVal::Bool(true) => {}
                        _ => return None,
                    }
                }
                match eval_expr(args.last()?, env)? {
                    ProbeVal::Bool(b) => Some(ProbeVal::Bool(b)),
                    _ => None,
                }
            }
            ProbeOp::Xor => {
                if args.len() < 2 {
                    return None;
                }
                let mut acc = false;
                for a in args {
                    let ProbeVal::Bool(b) = eval_expr(a, env)? else {
                        return None;
                    };
                    acc ^= b;
                }
                Some(ProbeVal::Bool(acc))
            }
            ProbeOp::Ite => {
                if args.len() != 3 {
                    return None;
                }
                let ProbeVal::Bool(c) = eval_expr(&args[0], env)? else {
                    return None;
                };
                if c {
                    eval_expr(&args[1], env)
                } else {
                    eval_expr(&args[2], env)
                }
            }
        },
    }
}

fn build_int_candidates(lo: i128, hi: i128, consts: &[i128], cap: usize) -> Vec<i128> {
    let mut out = Vec::with_capacity(cap);
    let mut push = |v: i128| {
        if out.len() < cap && v >= lo && v <= hi && !out.contains(&v) {
            out.push(v);
        }
    };
    // Priority 1: simplest human-readable values (`-1, 0, 1, 2`).
    for v in [-1, 0, 1, 2] {
        push(v);
    }
    // Priority 2: variable's own inferred interval endpoints & midpoint.
    let lo_bounded = lo > (i64::MIN as i128) / 2;
    let hi_bounded = hi < (i64::MAX as i128) / 2;
    if lo_bounded {
        push(lo);
        if let Some(p) = lo.checked_add(1) {
            push(p);
        }
    }
    if hi_bounded {
        push(hi);
        if let Some(m) = hi.checked_sub(1) {
            push(m);
        }
    }
    if lo_bounded && hi_bounded {
        push(lo + (hi - lo) / 2);
    }
    // Priority 3: constants extracted from premises & goal (`c - 1, c, c + 1` and negated).
    for &c in consts {
        for delta in [-1i128, 0, 1] {
            if let Some(v) = c.checked_add(delta) {
                push(v);
            }
        }
        if let Some(nc) = c.checked_neg() {
            for delta in [-1i128, 0, 1] {
                if let Some(v) = nc.checked_add(delta) {
                    push(v);
                }
            }
        }
    }
    // Priority 4: fallback probe values.
    for v in [-2, 10, -10, 100, -100] {
        push(v);
    }
    out
}

/// Attempts a 100%-sound, zero-Z3 concrete counterexample search over pure `Int`/`Bool` SMT queries.
/// Returns `Some(counterexample_map)` ONLY when every premise in `q.premises` evaluates to `true`
/// and `q.goal` evaluates to `false` under exact mathematical integer semantics.
pub(crate) fn try_probe_smt_counterexample(q: &SmtQuery) -> Option<BTreeMap<String, String>> {
    // 0. Never probe queries with dropped premises (e.g. COI/QF subqueries or unencoded premises)
    //    or queries requiring exact fixed-width bitvector wraparound semantics.
    if !q.allow_concrete_probe || q.dropped_premise || super::bv::query_prefers_qfbv(q) {
        return None;
    }

    // 1. Parse goal and EVERY premise into the closed pure Int/Bool fragment.
    let parsed_goal = parse_sexpr(&q.goal)?;
    let mut parsed_premises = Vec::with_capacity(q.premises.len());
    for p in &q.premises {
        parsed_premises.push(parse_sexpr(p)?);
    }

    // 2. Map every SMT symbol to its original name & sort and verify ALL referenced vars are Int/Bool.
    let mut sym_info: BTreeMap<String, (String, SmtSort)> = BTreeMap::new();
    for (orig, &sort) in &q.vars {
        let sym = smt_ident(orig);
        if let Some((_, prev_sort)) = sym_info.get(&sym)
            && *prev_sort != sort
        {
            return None;
        }
        sym_info.insert(sym, (orig.clone(), sort));
    }
    let adt_syms: BTreeSet<String> = q.adt_vars.keys().map(|k| smt_ident(k)).collect();

    let mut all_vars = BTreeSet::new();
    let mut extracted_consts = Vec::new();
    for p in &parsed_premises {
        collect_vars_and_consts(p, &mut all_vars, &mut extracted_consts);
    }
    collect_vars_and_consts(&parsed_goal, &mut all_vars, &mut extracted_consts);

    let mut nonneg_syms: BTreeSet<String> = BTreeSet::new();
    let mut var_sorts: BTreeMap<String, SmtSort> = BTreeMap::new();
    for sym in &all_vars {
        if adt_syms.contains(sym)
            || q.pure_fns.contains_key(sym)
            || q.adt_registry.lookup_variant(sym).is_some()
        {
            return None;
        }
        if let Some((orig, sort)) = sym_info.get(sym) {
            if !matches!(sort, SmtSort::Int | SmtSort::Bool) || q.pure_fns.contains_key(orig) {
                return None;
            }
            var_sorts.insert(sym.clone(), *sort);
            if sym.starts_with("__len__") || q.uint64_vars.contains(orig) {
                nonneg_syms.insert(sym.clone());
            }
        } else if sym.starts_with("__len__") {
            var_sorts.insert(sym.clone(), SmtSort::Int);
            nonneg_syms.insert(sym.clone());
        } else {
            // Undeclared symbol (e.g. nullary ADT constructor or opaque constant) -> bail out!
            return None;
        }
    }

    // 3. Flatten top-level `(and ...)` conjuncts and extract acyclic defining equalities.
    let mut flat_conjuncts = Vec::new();
    for p in &parsed_premises {
        flatten_and(p, &mut flat_conjuncts);
    }

    let mut defs: BTreeMap<String, ProbeExpr> = BTreeMap::new();
    // Pass A: prefer eliminating internal/derived symbols (`__val`, `result`, `__ssa_*`, ...) first.
    // Pass B: eliminate remaining acyclic derived equalities.
    for internal_only in [true, false] {
        for c in &flat_conjuncts {
            let ProbeExpr::App(ProbeOp::Eq, args) = c else {
                continue;
            };
            if args.len() != 2 {
                continue;
            }
            let candidates: [Option<(&str, &ProbeExpr)>; 2] = [
                match &args[0] {
                    ProbeExpr::Var(v) => Some((v.as_str(), &args[1])),
                    _ => None,
                },
                match &args[1] {
                    ProbeExpr::Var(v) => Some((v.as_str(), &args[0])),
                    _ => None,
                },
            ];
            // Pick an internal var before a user var if both sides are vars (e.g. `(= __val x)`).
            let chosen = candidates
                .into_iter()
                .flatten()
                .find(|(v, rhs)| {
                    (!internal_only || is_internal_sym(v))
                        && !defs.contains_key(*v)
                        && !expr_mentions_var(rhs, v)
                        && !would_create_cycle(v, rhs, &defs)
                });
            if let Some((v, rhs)) = chosen {
                defs.insert(v.to_string(), rhs.clone());
            }
        }
    }
    let ordered_defs = topo_sort_defs(&defs);

    // 4. Identify independent free variables and cap search space.
    let mut free_ints = Vec::new();
    let mut free_bools = Vec::new();
    for sym in &all_vars {
        if defs.contains_key(sym) {
            continue;
        }
        match var_sorts.get(sym) {
            Some(SmtSort::Int) => free_ints.push(sym.clone()),
            Some(SmtSort::Bool) => free_bools.push(sym.clone()),
            _ => return None,
        }
    }
    if free_ints.len() > 3 || free_bools.len() > 3 || free_ints.len() + free_bools.len() > 4 {
        return None;
    }

    // 5. Infer sound per-variable interval bounds for free Int vars.
    let mut bounds: BTreeMap<String, (i128, i128)> = BTreeMap::new();
    for sym in &free_ints {
        let lo = if nonneg_syms.contains(sym) {
            0
        } else {
            i64::MIN as i128
        };
        bounds.insert(sym.clone(), (lo, i64::MAX as i128));
    }
    for c in &flat_conjuncts {
        tighten_bounds_from_conjunct(c, &mut bounds);
    }
    for &(lo, hi) in bounds.values() {
        if lo > hi {
            // Contradictory premises -> vacuous truth, cannot refute.
            return None;
        }
    }

    let per_int_cap = match free_ints.len() {
        0 => 1,
        1 => 24,
        2 => 10,
        _ => 5,
    };
    let mut free_var_domains: Vec<(String, Vec<ProbeVal>)> = Vec::new();
    for sym in &free_ints {
        let (lo, hi) = bounds[sym];
        let vals: Vec<ProbeVal> = build_int_candidates(lo, hi, &extracted_consts, per_int_cap)
            .into_iter()
            .map(ProbeVal::Int)
            .collect();
        if vals.is_empty() {
            return None;
        }
        free_var_domains.push((sym.clone(), vals));
    }
    for sym in &free_bools {
        free_var_domains.push((sym.clone(), vec![ProbeVal::Bool(false), ProbeVal::Bool(true)]));
    }

    // 6. Deterministic bounded Cartesian product search (<= MAX_TOTAL_EVALS evaluations).
    let mut evals = 0usize;
    let mut env = BTreeMap::new();

    #[allow(clippy::too_many_arguments)]
    fn search(
        idx: usize,
        domains: &[(String, Vec<ProbeVal>)],
        ordered_defs: &[(String, ProbeExpr)],
        var_sorts: &BTreeMap<String, SmtSort>,
        nonneg_syms: &BTreeSet<String>,
        parsed_premises: &[ProbeExpr],
        parsed_goal: &ProbeExpr,
        env: &mut BTreeMap<String, ProbeVal>,
        evals: &mut usize,
    ) -> bool {
        if *evals >= MAX_TOTAL_EVALS {
            return false;
        }
        if idx == domains.len() {
            *evals += 1;
            // Compute all derived definitions in topological order.
            for (dvar, drhs) in ordered_defs {
                let Some(val) = eval_expr(drhs, env) else {
                    return false;
                };
                match (var_sorts.get(dvar), val) {
                    (Some(SmtSort::Int), ProbeVal::Int(n)) => {
                        if n < i64::MIN as i128 || n > i64::MAX as i128 {
                            return false;
                        }
                        if nonneg_syms.contains(dvar) && n < 0 {
                            return false;
                        }
                    }
                    (Some(SmtSort::Bool), ProbeVal::Bool(_)) => {}
                    _ => return false,
                }
                env.insert(dvar.clone(), val);
            }
            // Soundness verification: EVERY premise MUST evaluate to true, goal MUST evaluate to false.
            for p in parsed_premises {
                if eval_expr(p, env) != Some(ProbeVal::Bool(true)) {
                    return false;
                }
            }
            return eval_expr(parsed_goal, env) == Some(ProbeVal::Bool(false));
        }
        let (name, vals) = &domains[idx];
        for &v in vals {
            env.insert(name.clone(), v);
            if search(
                idx + 1,
                domains,
                ordered_defs,
                var_sorts,
                nonneg_syms,
                parsed_premises,
                parsed_goal,
                env,
                evals,
            ) {
                return true;
            }
            if *evals >= MAX_TOTAL_EVALS {
                return false;
            }
        }
        false
    }

    if !search(
        0,
        &free_var_domains,
        &ordered_defs,
        &var_sorts,
        &nonneg_syms,
        &parsed_premises,
        &parsed_goal,
        &mut env,
        &mut evals,
    ) {
        return None;
    }

    // 7. Format counterexample matching `parse_z3_model` user-variable conventions.
    let mut ce = BTreeMap::new();
    for (sym, val) in &env {
        let display_name = if let Some((orig, _)) = sym_info.get(sym) {
            if orig.starts_with("__ssa_")
                || orig.starts_with("__up_")
                || orig.starts_with("__uc_")
                || orig.starts_with("__sh_")
                || orig.starts_with("__dec_entry")
                || orig.starts_with("__call_ret_")
            {
                continue;
            }
            if let Some(rest) = orig.strip_prefix("__len__") {
                format!("len({})", rest.replace("__", "."))
            } else {
                orig.clone()
            }
        } else if let Some(rest) = sym.strip_prefix("__len__") {
            format!("len({})", rest.replace("__", "."))
        } else {
            continue;
        };
        let formatted = match val {
            ProbeVal::Int(n) => n.to_string(),
            ProbeVal::Bool(b) => b.to_string(),
        };
        ce.insert(display_name, formatted);
    }
    Some(ce)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_int_query(vars: &[&str], premises: &[&str], goal: &str) -> SmtQuery {
        let mut q = SmtQuery::new(BTreeMap::new());
        for v in vars {
            q.declare_int((*v).to_string());
        }
        for p in premises {
            q.premises.push((*p).to_string());
        }
        q.goal = goal.to_string();
        q
    }

    #[test]
    fn probe_refutes_remaining_unconstrained_used_without_z3() {
        let q = mk_int_query(
            &["used", "__val"],
            &["(= __val (- 100 used))"],
            "(and (<= 0 __val) (<= __val 100))",
        );
        let ce = try_probe_smt_counterexample(&q).expect("must find counterexample");
        assert_eq!(ce.get("used").map(String::as_str), Some("-1"));
        assert_eq!(ce.get("__val").map(String::as_str), Some("101"));
    }

    #[test]
    fn probe_never_refutes_valid_remaining_with_percent_param() {
        let q = mk_int_query(
            &["used", "__val"],
            &[
                "(and (<= 0 used) (<= used 100))",
                "(= __val (- 100 used))",
            ],
            "(and (<= 0 __val) (<= __val 100))",
        );
        assert!(try_probe_smt_counterexample(&q).is_none());
    }

    #[test]
    fn probe_finds_counterexample_inside_bounded_interval() {
        let q = mk_int_query(
            &["x"],
            &["(and (<= 10 x) (<= x 20))"],
            "(>= x 15)",
        );
        let ce = try_probe_smt_counterexample(&q).expect("must find x in [10, 14]");
        let x: i64 = ce.get("x").unwrap().parse().unwrap();
        assert!((10..15).contains(&x), "counterexample x={x} out of expected range");
    }

    #[test]
    fn probe_eliminates_derived_equality_chains() {
        let q = mk_int_query(
            &["x", "y", "__val"],
            &[
                "(and (<= 0 x) (<= x 10))",
                "(= y (+ x 1))",
                "(= __val (* y 2))",
            ],
            "(<= __val 20)",
        );
        let ce = try_probe_smt_counterexample(&q).expect("x=10 gives __val=22 > 20");
        assert_eq!(ce.get("x").map(String::as_str), Some("10"));
        assert_eq!(ce.get("__val").map(String::as_str), Some("22"));
    }

    #[test]
    fn probe_bails_out_on_opaque_function_or_dropped_premise() {
        let q_opaque = mk_int_query(
            &["x"],
            &["(> (helper x) 0)"],
            "(>= x 0)",
        );
        assert!(
            try_probe_smt_counterexample(&q_opaque).is_none(),
            "opaque function premise MUST bail out with None"
        );

        let mut q_dropped = mk_int_query(&["x"], &[], "(>= x 0)");
        q_dropped.dropped_premise = true;
        assert!(
            try_probe_smt_counterexample(&q_dropped).is_none(),
            "dropped premise MUST bail out with None"
        );
    }

    #[test]
    fn probe_bails_out_on_contradictory_premises() {
        let q = mk_int_query(&["x"], &["(> x 10)", "(< x 5)"], "(= x 0)");
        assert!(try_probe_smt_counterexample(&q).is_none());
    }

    #[test]
    fn probe_respects_implicit_len_nonnegativity() {
        let q = mk_int_query(&[], &[], "(>= __len__xs 0)");
        assert!(
            try_probe_smt_counterexample(&q).is_none(),
            "__len__* is implicitly >= 0 and MUST NOT be assigned -1"
        );
    }

    #[test]
    fn probe_euclidean_div_mod_and_div_by_zero_guard() {
        // In SMT-LIB2, (div (- 7) 3) == -3 and (mod (- 7) 3) == 2.
        let q_valid = mk_int_query(
            &["a"],
            &["(= a (- 7))"],
            "(and (= (div a 3) (- 3)) (= (mod a 3) 2))",
        );
        assert!(try_probe_smt_counterexample(&q_valid).is_none());

        // Guarded division premise short-circuits when b == 0 without crashing.
        let q_guarded = mk_int_query(
            &["a", "b"],
            &["(>= b 0)", "(=> (not (= b 0)) (> (div a b) 0))"],
            "(> b 0)",
        );
        let ce = try_probe_smt_counterexample(&q_guarded).expect("b=0 satisfies guarded premise");
        assert_eq!(ce.get("b").map(String::as_str), Some("0"));
    }
}

