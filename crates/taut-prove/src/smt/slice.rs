//! Sound Cone-of-Influence (COI) Premise Slicing & Precise SMT-LIB2 Logic Classification.
//!
//! Soundness invariant:
//! - COI slicing retains ONLY a subset `Γ' ⊆ Γ` of premises reachable from the target goal(s)
//!   via free non-builtin SMT symbols (plus transitive pure-fn callees and 0-symbol constant
//!   premises like `false`).
//! - By monotonicity of classical logic, `UNSAT(Γ' ∧ ¬φ) ⟹ UNSAT(Γ ∧ ¬φ)`.
//! - Whenever a sliced query returns `SAT` or `Unknown`, callers MUST retry with the full
//!   unsliced premise set before reporting a counterexample or `Unknown` on mandatory queries.

use super::*;

/// Returns `true` iff `tok` is a user/verifier symbol rather than an SMT-LIB2 keyword, sort,
/// built-in operator, literal, or attribute.
///
/// NOTE: User variables in Taut (e.g. `rem`, `map`, `fp`, `extract`, `concat`) are NOT renamed by
/// `smt_ident`, so callers MUST pass `declared_user_syms` (every declared var/ADT/pure-fn symbol
/// in the `SmtQuery`) so a declared user identifier is NEVER misclassified as an SMT builtin!
pub(super) fn is_coi_symbol(tok: &str, declared_user_syms: &BTreeSet<String>) -> bool {
    if tok.is_empty()
        || tok.starts_with(':')
        || tok.starts_with('"')
        || tok.starts_with("#x")
        || tok.starts_with("#b")
        || tok
            .bytes()
            .all(|b| b.is_ascii_digit() || b == b'.' || b == b'-')
    {
        return false;
    }
    if declared_user_syms.contains(tok) {
        return true;
    }
    !matches!(
        tok,
        // Core / Boolean / SMT-LIB2 binders
        "and"
            | "or"
            | "not"
            | "xor"
            | "=>"
            | "="
            | "distinct"
            | "ite"
            | "let"
            | "forall"
            | "exists"
            | "true"
            | "false"
            | "!"
            | "as"
            | "_"
            | "const"
            | "Bool"
            // Int / Real arithmetic
            | "+"
            | "-"
            | "*"
            | "/"
            | "div"
            | "mod"
            | "abs"
            | "<"
            | "<="
            | ">"
            | ">="
            | "Int"
            | "Real"
            | "to_real"
            | "to_int"
            | "is_int"
            // Arrays / Sequences / Strings
            | "Array"
            | "select"
            | "store"
            | "Seq"
            | "seq.empty"
            | "seq.unit"
            | "seq.++"
            | "seq.nth"
            | "seq.len"
            | "seq.extract"
            | "seq.update"
            | "String"
            | "str.len"
            | "str.++"
            | "str.at"
            | "str.substr"
            | "str.contains"
            | "str.indexof"
            | "str.prefixof"
            | "str.suffixof"
            | "str.in_re"
            // BitVectors (critical: prevents unrelated bitwise ops from linking COI components!)
            | "BitVec"
            | "int2bv"
            | "bv2int"
            | "bv2nat"
            | "bvand"
            | "bvor"
            | "bvxor"
            | "bvnot"
            | "bvneg"
            | "bvadd"
            | "bvsub"
            | "bvmul"
            | "bvudiv"
            | "bvurem"
            | "bvsdiv"
            | "bvsrem"
            | "bvsmod"
            | "bvshl"
            | "bvlshr"
            | "bvashr"
            | "bvult"
            | "bvule"
            | "bvugt"
            | "bvuge"
            | "bvslt"
            | "bvsle"
            | "bvsgt"
            | "bvsge"
            | "zero_extend"
            | "sign_extend"
            // IEEE-754 FloatingPoint
            | "Float64"
            | "Float32"
            | "FloatingPoint"
            | "RoundingMode"
            | "RNE"
            | "RNA"
            | "RTP"
            | "RTN"
            | "RTZ"
            | "roundNearestTiesToEven"
            | "to_fp"
            | "fp.add"
            | "fp.sub"
            | "fp.mul"
            | "fp.div"
            | "fp.neg"
            | "fp.abs"
            | "fp.sqrt"
            | "fp.fma"
            | "fp.rem"
            | "fp.min"
            | "fp.max"
            | "fp.roundToIntegral"
            | "fp.to_real"
            | "fp.to_sbv"
            | "fp.to_ubv"
            | "fp.lt"
            | "fp.leq"
            | "fp.gt"
            | "fp.geq"
            | "fp.eq"
            | "fp.isNaN"
            | "fp.isInfinite"
            | "fp.isNormal"
            | "fp.isSubnormal"
            | "fp.isZero"
            | "fp.isPositive"
            | "fp.isNegative"
            | "NaN"
            | "+oo"
            | "-oo"
            | "+zero"
            | "-zero"
            // Built-in Option/Result ADT constructors/accessors
            | "TautOptionInt"
            | "TautResultInt"
            | "TN_Some"
            | "TN_None"
            | "TN_Ok"
            | "TN_Err"
            | "tn_some_val"
            | "tn_ok_val"
            | "tn_err_val"
            | "TautSome"
            | "TautNone"
            | "TautOk"
            | "TautErr"
            | "taut_some_val"
            | "taut_ok_val"
            | "taut_err_val"
    )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Tok<'a> {
    LParen,
    RParen,
    Atom(&'a str),
}

fn tokenize_smt<'a>(s: &'a str) -> Vec<Tok<'a>> {
    let bytes = s.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut out = Vec::new();
    while i < n {
        match bytes[i] {
            b' ' | b'\t' | b'\n' | b'\r' => i += 1,
            b';' => {
                while i < n && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'(' => {
                out.push(Tok::LParen);
                i += 1;
            }
            b')' => {
                out.push(Tok::RParen);
                i += 1;
            }
            b'"' => {
                let start = i;
                i += 1;
                while i < n {
                    if bytes[i] == b'"' {
                        if i + 1 < n && bytes[i + 1] == b'"' {
                            i += 2;
                        } else {
                            i += 1;
                            break;
                        }
                    } else {
                        i += 1;
                    }
                }
                out.push(Tok::Atom(&s[start..i]));
            }
            _ => {
                let start = i;
                while i < n && !matches!(bytes[i], b' ' | b'\t' | b'\n' | b'\r' | b'(' | b')' | b';') {
                    i += 1;
                }
                out.push(Tok::Atom(&s[start..i]));
            }
        }
    }
    out
}

fn skip_sexp(toks: &[Tok<'_>], pos: usize) -> usize {
    if pos >= toks.len() {
        return pos;
    }
    match toks[pos] {
        Tok::Atom(_) => pos + 1,
        Tok::LParen => {
            let mut i = pos + 1;
            let mut depth = 1usize;
            while i < toks.len() && depth > 0 {
                match toks[i] {
                    Tok::LParen => depth += 1,
                    Tok::RParen => depth -= 1,
                    Tok::Atom(_) => {}
                }
                i += 1;
            }
            i
        }
        Tok::RParen => pos + 1,
    }
}

fn collect_free_sexp<'a>(
    toks: &[Tok<'a>],
    pos: usize,
    bound: &mut Vec<&'a str>,
    declared_user_syms: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) -> usize {
    if pos >= toks.len() {
        return pos;
    }
    match toks[pos] {
        Tok::Atom(a) => {
            if is_coi_symbol(a, declared_user_syms) && !bound.contains(&a) {
                out.insert(a.to_string());
            }
            pos + 1
        }
        Tok::RParen => pos + 1,
        Tok::LParen => {
            if pos + 1 >= toks.len() {
                return pos + 1;
            }
            if let Tok::Atom(head) = toks[pos + 1] {
                if head == "forall" || head == "exists" {
                    // (forall ((v1 S1) (v2 S2) ...) body)
                    let mut i = pos + 2;
                    let saved = bound.len();
                    if i < toks.len() && toks[i] == Tok::LParen {
                        i += 1;
                        while i < toks.len() && toks[i] != Tok::RParen {
                            if toks[i] == Tok::LParen {
                                if let Some(Tok::Atom(v)) = toks.get(i + 1) {
                                    bound.push(v);
                                }
                                i = skip_sexp(toks, i);
                            } else {
                                i += 1;
                            }
                        }
                        if i < toks.len() && toks[i] == Tok::RParen {
                            i += 1;
                        }
                    }
                    while i < toks.len() && toks[i] != Tok::RParen {
                        i = collect_free_sexp(toks, i, bound, declared_user_syms, out);
                    }
                    bound.truncate(saved);
                    return if i < toks.len() { i + 1 } else { i };
                }
                if head == "let" {
                    // (let ((v1 e1) (v2 e2) ...) body)
                    let mut i = pos + 2;
                    let saved = bound.len();
                    let mut new_vars: Vec<&'a str> = Vec::new();
                    if i < toks.len() && toks[i] == Tok::LParen {
                        i += 1;
                        while i < toks.len() && toks[i] != Tok::RParen {
                            if toks[i] == Tok::LParen {
                                if let Some(Tok::Atom(v)) = toks.get(i + 1) {
                                    new_vars.push(v);
                                    let mut bi = i + 2;
                                    while bi < toks.len() && toks[bi] != Tok::RParen {
                                        bi = collect_free_sexp(
                                            toks,
                                            bi,
                                            bound,
                                            declared_user_syms,
                                            out,
                                        );
                                    }
                                    i = if bi < toks.len() { bi + 1 } else { bi };
                                } else {
                                    i = skip_sexp(toks, i);
                                }
                            } else {
                                i += 1;
                            }
                        }
                        if i < toks.len() && toks[i] == Tok::RParen {
                            i += 1;
                        }
                    }
                    bound.extend(new_vars);
                    while i < toks.len() && toks[i] != Tok::RParen {
                        i = collect_free_sexp(toks, i, bound, declared_user_syms, out);
                    }
                    bound.truncate(saved);
                    return if i < toks.len() { i + 1 } else { i };
                }
                // Skip SMT-LIB2 indexed operator heads like `(_ extract 7 0)` / `(_ int2bv 64)`
                // and `(fp #b0 #b... #x...)` without treating operator names as user symbols.
                if head == "_" || head == "fp" {
                    let mut i = pos + 2;
                    while i < toks.len() && toks[i] != Tok::RParen {
                        if head == "_" && i == pos + 2 {
                            i += 1;
                            continue;
                        }
                        i = collect_free_sexp(toks, i, bound, declared_user_syms, out);
                    }
                    return if i < toks.len() { i + 1 } else { i };
                }
            }
            let mut i = pos + 1;
            while i < toks.len() && toks[i] != Tok::RParen {
                i = collect_free_sexp(toks, i, bound, declared_user_syms, out);
            }
            if i < toks.len() { i + 1 } else { i }
        }
    }
}

/// Collects free non-builtin SMT symbols in `expr`, ignoring quantifier/let-bound variable names.
pub(super) fn collect_free_coi_symbols(
    expr: &str,
    declared_user_syms: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    let toks = tokenize_smt(expr);
    let mut bound = Vec::new();
    let mut i = 0usize;
    while i < toks.len() {
        i = collect_free_sexp(&toks, i, &mut bound, declared_user_syms, out);
    }
}

fn expand_pure_fn_symbols(
    query: &SmtQuery,
    relevant: &mut BTreeSet<String>,
    expanded_fns: &mut BTreeSet<String>,
) {
    let mut stack: Vec<String> = Vec::new();
    for name in query.pure_fns.keys() {
        let sym = smt_ident(name);
        if relevant.contains(&sym) && expanded_fns.insert(name.clone()) {
            stack.push(name.clone());
        }
    }
    while let Some(cur) = stack.pop() {
        let Some(f) = query.pure_fns.get(&cur) else {
            continue;
        };
        if query.is_effectively_opaque(f) {
            continue;
        }
        let mut deps = Vec::new();
        collect_calls_in_block(&f.body, &mut deps);
        for d in deps {
            if query.pure_fns.contains_key(&d) {
                relevant.insert(smt_ident(&d));
                if expanded_fns.insert(d.clone()) {
                    stack.push(d);
                }
            }
        }
    }
}

/// If `expr` is a top-level defining equality `(= <lhs_sym> <rhs>)` where `<lhs_sym>` is a
/// bare non-builtin identifier that does NOT occur free in `<rhs>`, returns `Some(<lhs_sym>)`.
/// Such an equality is a pure conservative definition: if `<lhs_sym>` occurs nowhere in any goal
/// or any other retained premise, dropping `(= <lhs_sym> <rhs>)` is equisatisfiable (both UNSAT-
/// sound and SAT-preserving) and prevents dead `let` bindings like `let half = count / 2` or
/// `let v0 = C ^ k0` from dragging unrelated theories into COI!
fn extract_non_recursive_def_lhs(
    expr: &str,
    declared_user_syms: &BTreeSet<String>,
) -> Option<String> {
    let toks = tokenize_smt(expr);
    if toks.len() < 5
        || toks[0] != Tok::LParen
        || toks[1] != Tok::Atom("=")
        || *toks.last()? != Tok::RParen
    {
        return None;
    }
    let Tok::Atom(lhs) = toks[2] else {
        return None;
    };
    if !is_coi_symbol(lhs, declared_user_syms) {
        return None;
    }
    // Ensure there is exactly 1 RHS S-expression covering `toks[3..toks.len()-1]`.
    let rhs_end = skip_sexp(&toks, 3);
    if rhs_end + 1 != toks.len() {
        return None;
    }
    let mut rhs_free = BTreeSet::new();
    let mut bound = Vec::new();
    collect_free_sexp(&toks, 3, &mut bound, declared_user_syms, &mut rhs_free);
    if rhs_free.contains(lhs) {
        return None;
    }
    Some(lhs.to_string())
}

/// Splits a single parenthesized SMT-LIB2 S-expression `(a b c ...)` into its top-level raw
/// substring elements `[a, b, c, ...]`. Returns `None` if `expr` is not a balanced parenthesized
/// S-expression.
fn split_top_level_sexp(expr: &str) -> Option<Vec<&str>> {
    let s = expr.trim();
    let bytes = s.as_bytes();
    if bytes.len() < 2 || bytes[0] != b'(' || *bytes.last()? != b')' {
        return None;
    }
    let mut parts = Vec::new();
    let mut i = 1usize;
    let end = bytes.len() - 1;
    while i < end {
        while i < end && matches!(bytes[i], b' ' | b'\t' | b'\n' | b'\r') {
            i += 1;
        }
        if i >= end {
            break;
        }
        let start = i;
        if bytes[i] == b'(' {
            let mut depth = 0usize;
            while i < end {
                match bytes[i] {
                    b'"' => {
                        i += 1;
                        let mut closed = false;
                        while i < end {
                            if bytes[i] == b'"' {
                                if i + 1 < end && bytes[i + 1] == b'"' {
                                    i += 2;
                                } else {
                                    i += 1;
                                    closed = true;
                                    break;
                                }
                            } else {
                                i += 1;
                            }
                        }
                        if !closed {
                            return None;
                        }
                    }
                    b'|' => {
                        i += 1;
                        let mut closed = false;
                        while i < end {
                            if bytes[i] == b'|' {
                                i += 1;
                                closed = true;
                                break;
                            }
                            i += 1;
                        }
                        if !closed {
                            return None;
                        }
                    }
                    b'(' => {
                        depth += 1;
                        i += 1;
                    }
                    b')' => {
                        depth = depth.saturating_sub(1);
                        i += 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    _ => i += 1,
                }
            }
            if depth != 0 {
                return None;
            }
        } else if bytes[i] == b'"' {
            i += 1;
            let mut closed = false;
            while i < end {
                if bytes[i] == b'"' {
                    if i + 1 < end && bytes[i + 1] == b'"' {
                        i += 2;
                    } else {
                        i += 1;
                        closed = true;
                        break;
                    }
                } else {
                    i += 1;
                }
            }
            if !closed {
                return None;
            }
        } else if bytes[i] == b'|' {
            i += 1;
            let mut closed = false;
            while i < end {
                if bytes[i] == b'|' {
                    i += 1;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return None;
            }
        } else if bytes[i] == b')' {
            return None;
        } else {
            while i < end
                && !matches!(bytes[i], b' ' | b'\t' | b'\n' | b'\r' | b'(' | b')' | b'"' | b'|')
            {
                i += 1;
            }
        }
        parts.push(&s[start..i]);
    }
    Some(parts)
}

fn collect_non_fp_ite_leaves<'a>(
    expr: &'a str,
    fp_syms: &BTreeSet<String>,
    out: &mut Vec<&'a str>,
    max_leaves: usize,
) -> bool {
    if !SmtQuery::smt_expr_uses_fp(expr, fp_syms) {
        if !out.contains(&expr) {
            if out.len() >= max_leaves {
                return false;
            }
            out.push(expr);
        }
        return true;
    }
    let Some(parts) = split_top_level_sexp(expr) else {
        return false;
    };
    if parts.len() == 4 && parts[0] == "ite" {
        collect_non_fp_ite_leaves(parts[2], fp_syms, out, max_leaves)
            && collect_non_fp_ite_leaves(parts[3], fp_syms, out, max_leaves)
    } else {
        false
    }
}

/// Sound first-order over-approximation for non-FP variables assigned under an IEEE-754 FP guard:
/// `(= x (ite fp_cond t e))` implies `(or (= x t) (= x e))` unconditionally for every `fp_cond`.
/// Preserving this linear disjunction during `drop_fp` COI slicing lets pure-integer invariants
/// (e.g. `piv_row` in `std.math.linalg::lu_solve`) discharge directly in `QF_LIA` instead of
/// dragging IEEE-754 `to_fp`/`fp.gt` bit-blasting into Z3 (`DEF-184`).
fn abstract_fp_guarded_non_fp_eq(expr: &str, fp_syms: &BTreeSet<String>) -> Option<String> {
    let parts = split_top_level_sexp(expr)?;
    if parts.len() != 3 || parts[0] != "=" {
        return None;
    }
    let lhs = parts[1];
    let rhs = parts[2];
    if SmtQuery::smt_expr_uses_fp(lhs, fp_syms) {
        return None;
    }
    let mut leaves = Vec::new();
    if !collect_non_fp_ite_leaves(rhs, fp_syms, &mut leaves, 16) || leaves.is_empty() {
        return None;
    }
    if leaves.len() == 1 {
        Some(format!("(= {} {})", lhs, leaves[0]))
    } else {
        let disjs: Vec<String> = leaves
            .into_iter()
            .map(|l| format!("(= {} {})", lhs, l))
            .collect();
        Some(format!("(or {})", disjs.join(" ")))
    }
}

/// Result of Cone-of-Influence (COI) premise slicing.
pub(super) struct CoiSliceResult {
    /// Soundly retained (or over-approximated) premises reachable from `goals`.
    pub premises: Vec<String>,
    /// `true` if any premise was dropped or over-approximated relative to `query.premises`.
    pub weakened: bool,
    /// `true` if any dropped or over-approximated premise (FP drop, FP-ITE abstraction, or
    /// non-LIA dead `__len__` elimination) actually touches a symbol in the goal's COI closure
    /// (or is a 0-symbol constant FP premise). When `false`, the retained `premises` form the
    /// exact symbol-connected component of `goals` even when `drop_fp` was enabled!
    pub lossy_connected: bool,
}

/// Computes the transitive Cone-of-Influence (COI) subset of `query.premises` reachable from
/// `goals` via shared free non-builtin SMT symbols (plus transitive pure-fn callees).
/// Always retains 0-symbol constant premises (e.g., `false`, `(= 1 2)`) so constant
/// contradictions are never dropped, eliminates dead pure definitions `(= dead_var rhs)`
/// whose LHS appears nowhere in `goals` or any other premise, and soundly over-approximates
/// FP-guarded `(= non_fp_var (ite fp_cond t e))` assignments to `(or (= non_fp_var t) (= non_fp_var e))`
/// when `drop_fp` is true.
pub(super) fn cone_of_influence_premises_for_goals_ex(
    query: &SmtQuery,
    goals: &[&str],
    drop_fp: bool,
    fp_syms: &BTreeSet<String>,
) -> CoiSliceResult {
    let mut declared_user_syms: BTreeSet<String> = BTreeSet::new();
    for k in query.vars.keys() {
        declared_user_syms.insert(smt_ident(k));
    }
    for k in query.adt_vars.keys() {
        declared_user_syms.insert(smt_ident(k));
    }
    for k in query.array_elem_sorts.keys() {
        declared_user_syms.insert(smt_ident(k));
    }
    for k in query.pure_fns.keys() {
        declared_user_syms.insert(smt_ident(k));
    }

    let mut relevant = BTreeSet::new();
    for g in goals {
        collect_free_coi_symbols(g, &declared_user_syms, &mut relevant);
    }
    let goal_syms = relevant.clone();
    let mut expanded_fns = BTreeSet::new();
    expand_pure_fn_symbols(query, &mut relevant, &mut expanded_fns);

    let mut eff_premises: Vec<Cow<'_, str>> = Vec::with_capacity(query.premises.len());
    let mut cand_toks: Vec<Option<Vec<String>>> = Vec::with_capacity(query.premises.len());
    let mut def_lhs: Vec<Option<String>> = Vec::with_capacity(query.premises.len());
    let mut included = vec![false; query.premises.len()];
    let mut dead_def = vec![false; query.premises.len()];
    let mut fp_abstracted = vec![false; query.premises.len()];
    let mut fp_dropped_indices: Vec<usize> = Vec::new();
    let mut non_lia_len_dropped: Vec<usize> = Vec::new();
    let mut abstracted_any = false;
    let mut sym_ref_count: BTreeMap<String, usize> = BTreeMap::new();
    for s in &goal_syms {
        *sym_ref_count.entry(s.clone()).or_insert(0) += 1;
    }

    for (i, p) in query.premises.iter().enumerate() {
        let eff_p: Cow<'_, str> = if drop_fp && SmtQuery::smt_expr_uses_fp(p, fp_syms) {
            if let Some(abs_p) = abstract_fp_guarded_non_fp_eq(p, fp_syms) {
                abstracted_any = true;
                fp_abstracted[i] = true;
                Cow::Owned(abs_p)
            } else {
                fp_dropped_indices.push(i);
                eff_premises.push(Cow::Borrowed(p.as_str()));
                cand_toks.push(None);
                def_lhs.push(None);
                continue;
            }
        } else {
            Cow::Borrowed(p.as_str())
        };
        let mut syms = BTreeSet::new();
        collect_free_coi_symbols(eff_p.as_ref(), &declared_user_syms, &mut syms);
        if syms.is_empty() {
            // Preserve 0-symbol constant premises (e.g. `false`, `(= 0 1)`).
            included[i] = true;
            eff_premises.push(eff_p);
            cand_toks.push(None);
            def_lhs.push(None);
            continue;
        }
        for s in &syms {
            *sym_ref_count.entry(s.clone()).or_insert(0) += 1;
        }
        def_lhs.push(extract_non_recursive_def_lhs(
            eff_p.as_ref(),
            &declared_user_syms,
        ));
        eff_premises.push(eff_p);
        cand_toks.push(Some(syms.into_iter().collect()));
    }

    // Iteratively eliminate dead pure definitions `(= lhs rhs)` where `lhs` is referenced ONLY
    // in that single defining equality (ref_count == 1) and nowhere in goals or other premises.
    // Note: keep linear `__len__*` definitions in exact mode because `render_smtlib` adds implicit
    // `(>= __len__* 0)` bounds; however:
    // - `(= __len__dst __len__src)` aliases add no new bound when `__len__dst` is dead (since
    //   `__len__src` already carries `(>= __len__src 0)`), and
    // - in `drop_fp` fast-path mode (which fails back to the full query on non-`unsat`), dead
    //   nonlinear/non-LIA `__len__*` defs such as `(= __len__a (* n n))` are dropped so purely
    //   linear goals stay in `QF_LIA` instead of escalating to `QF_NIA`.
    loop {
        let mut eliminated = false;
        for i in 0..query.premises.len() {
            if dead_def[i] {
                continue;
            }
            let Some(ref lhs) = def_lhs[i] else {
                continue;
            };
            if sym_ref_count.get(lhs).copied().unwrap_or(0) != 1 {
                continue;
            }
            if lhs.starts_with("__len__") {
                let is_len_alias = split_top_level_sexp(eff_premises[i].as_ref())
                    .map(|parts| {
                        parts.len() == 3
                            && parts[0] == "="
                            && parts[2].trim().starts_with("__len__")
                    })
                    .unwrap_or(false);
                let drop_non_lia_len =
                    drop_fp && classify_smt_logic(&[eff_premises[i].as_ref()]) != "QF_LIA";
                if !is_len_alias && !drop_non_lia_len {
                    continue;
                }
                if drop_non_lia_len {
                    abstracted_any = true;
                    non_lia_len_dropped.push(i);
                }
            }
            dead_def[i] = true;
            if let Some(ref syms) = cand_toks[i] {
                for s in syms {
                    if let Some(c) = sym_ref_count.get_mut(s) {
                        *c = c.saturating_sub(1);
                    }
                }
            }
            eliminated = true;
        }
        if !eliminated {
            break;
        }
    }

    if !relevant.is_empty() {
        loop {
            let mut changed = false;
            for (i, syms_opt) in cand_toks.iter().enumerate() {
                if included[i] || dead_def[i] {
                    continue;
                }
                let Some(syms) = syms_opt else { continue };
                if syms.iter().any(|t| relevant.contains(t)) {
                    included[i] = true;
                    for t in syms {
                        relevant.insert(t.clone());
                    }
                    expand_pure_fn_symbols(query, &mut relevant, &mut expanded_fns);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    let mut lossy_connected = fp_abstracted
        .iter()
        .enumerate()
        .any(|(i, &abs)| abs && included[i]);
    if !lossy_connected && !fp_dropped_indices.is_empty() {
        let mut syms = BTreeSet::new();
        for i in fp_dropped_indices {
            syms.clear();
            collect_free_coi_symbols(&query.premises[i], &declared_user_syms, &mut syms);
            if syms.is_empty() || syms.iter().any(|t| relevant.contains(t)) {
                lossy_connected = true;
                break;
            }
        }
    }
    if !lossy_connected && !non_lia_len_dropped.is_empty() {
        for i in non_lia_len_dropped {
            if let Some(ref syms) = cand_toks[i]
                && syms.iter().any(|t| relevant.contains(t))
            {
                lossy_connected = true;
                break;
            }
        }
    }

    let out: Vec<String> = eff_premises
        .into_iter()
        .enumerate()
        .filter_map(|(i, p)| included[i].then(|| p.into_owned()))
        .collect();
    let weakened = abstracted_any || out.len() < query.premises.len();
    CoiSliceResult {
        premises: out,
        weakened,
        lossy_connected,
    }
}

pub(super) fn cone_of_influence_premises_for_goals(
    query: &SmtQuery,
    goals: &[&str],
    drop_fp: bool,
    fp_syms: &BTreeSet<String>,
) -> Vec<String> {
    cone_of_influence_premises_for_goals_ex(query, goals, drop_fp, fp_syms).premises
}

#[derive(Default)]
struct LogicFeatures {
    has_quant: bool,
    has_adt: bool,
    has_const_arr: bool,
    has_seq: bool,
    has_str: bool,
    has_fp: bool,
    has_real: bool,
    has_bv: bool,
    has_int: bool,
    has_arr: bool,
    has_uf: bool,
    has_nia: bool,
}

fn is_unsigned_numeral(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

fn is_decimal_numeral(s: &str) -> bool {
    let mut saw_dot = false;
    let mut digits = 0usize;
    for b in s.bytes() {
        if b.is_ascii_digit() {
            digits += 1;
        } else if b == b'.' && !saw_dot {
            saw_dot = true;
        } else {
            return false;
        }
    }
    saw_dot && digits > 0
}

/// Returns `true` if the S-expression at `toks[pos]` is a numeric constant (`N`, `(- N)`, `D.D`, `(- D.D)`).
fn is_smt_num_const(toks: &[Tok<'_>], pos: usize) -> bool {
    match toks.get(pos) {
        Some(Tok::Atom(a)) => is_unsigned_numeral(a) || is_decimal_numeral(a),
        Some(Tok::LParen) => {
            matches!(
                (toks.get(pos + 1), toks.get(pos + 2), toks.get(pos + 3)),
                (Some(Tok::Atom("-")), Some(Tok::Atom(a)), Some(Tok::RParen))
                    if is_unsigned_numeral(a) || is_decimal_numeral(a)
            )
        }
        _ => false,
    }
}

/// Returns `true` if `toks[pos]` is a strictly positive integer numeral (`> 0`).
fn is_smt_pos_int_const(toks: &[Tok<'_>], pos: usize) -> bool {
    matches!(
        toks.get(pos),
        Some(Tok::Atom(a)) if is_unsigned_numeral(a) && a.bytes().any(|b| b != b'0')
    )
}

fn scan_logic_sexp(toks: &[Tok<'_>], pos: usize, feat: &mut LogicFeatures) -> usize {
    if pos >= toks.len() {
        return pos;
    }
    match toks[pos] {
        Tok::Atom(a) => {
            if a.starts_with('"') || a == "String" || a.starts_with("str.") {
                feat.has_str = true;
            } else if a == "Seq" || a.starts_with("seq.") {
                feat.has_seq = true;
            } else if a == "Float64"
                || a == "Float32"
                || a == "FloatingPoint"
                || a == "RoundingMode"
                || a == "to_fp"
                || a.starts_with("fp.")
            {
                feat.has_fp = true;
            } else if a == "Real" || a == "to_real" || a == "to_int" || a == "is_int" {
                feat.has_real = true;
            } else if a == "BitVec"
                || a == "int2bv"
                || a == "bv2int"
                || a == "bv2nat"
                || a.starts_with("#x")
                || a.starts_with("#b")
                || a.starts_with("bv")
                    && matches!(
                        a,
                        "bvand"
                            | "bvor"
                            | "bvxor"
                            | "bvnot"
                            | "bvneg"
                            | "bvadd"
                            | "bvsub"
                            | "bvmul"
                            | "bvudiv"
                            | "bvurem"
                            | "bvsdiv"
                            | "bvsrem"
                            | "bvsmod"
                            | "bvshl"
                            | "bvlshr"
                            | "bvashr"
                            | "bvult"
                            | "bvule"
                            | "bvugt"
                            | "bvuge"
                            | "bvslt"
                            | "bvsle"
                            | "bvsgt"
                            | "bvsge"
                    )
            {
                feat.has_bv = true;
            } else if a == "Int" {
                feat.has_int = true;
            } else if a == "Array" {
                feat.has_arr = true;
            }
            pos + 1
        }
        Tok::RParen => pos + 1,
        Tok::LParen => {
            if let Some(Tok::Atom(head)) = toks.get(pos + 1) {
                match *head {
                    "forall" | "exists" => feat.has_quant = true,
                    "declare-datatypes" | "declare-datatype" => feat.has_adt = true,
                    "declare-fun" => {
                        // Only non-nullary `(declare-fun f (S1 ...) R)` requires UF; nullary
                        // `(declare-fun c () S)` is just a constant declaration.
                        if matches!(toks.get(pos + 3), Some(Tok::LParen))
                            && !matches!(toks.get(pos + 4), Some(Tok::RParen))
                        {
                            feat.has_uf = true;
                        }
                    }
                    "select" | "store" => feat.has_arr = true,
                    "as" => {
                        if matches!(toks.get(pos + 2), Some(Tok::Atom("const"))) {
                            feat.has_const_arr = true;
                            feat.has_arr = true;
                        }
                    }
                    "*" => {
                        let mut arg_pos = pos + 2;
                        let mut non_const = 0usize;
                        while arg_pos < toks.len() && toks[arg_pos] != Tok::RParen {
                            if !is_smt_num_const(toks, arg_pos) {
                                non_const += 1;
                            }
                            arg_pos = scan_logic_sexp(toks, arg_pos, feat);
                        }
                        if non_const >= 2 {
                            feat.has_nia = true;
                        }
                        return if arg_pos < toks.len() { arg_pos + 1 } else { arg_pos };
                    }
                    "div" | "mod" | "rem" => {
                        feat.has_int = true;
                        let mut arg_pos = pos + 2;
                        let mut arg_idx = 0usize;
                        while arg_pos < toks.len() && toks[arg_pos] != Tok::RParen {
                            if arg_idx == 1 && !is_smt_pos_int_const(toks, arg_pos) {
                                feat.has_nia = true;
                            }
                            arg_pos = scan_logic_sexp(toks, arg_pos, feat);
                            arg_idx += 1;
                        }
                        return if arg_pos < toks.len() { arg_pos + 1 } else { arg_pos };
                    }
                    "/" => {
                        feat.has_real = true;
                        let mut arg_pos = pos + 2;
                        let mut arg_idx = 0usize;
                        while arg_pos < toks.len() && toks[arg_pos] != Tok::RParen {
                            if arg_idx == 1 && !is_smt_num_const(toks, arg_pos) {
                                feat.has_nia = true;
                            }
                            arg_pos = scan_logic_sexp(toks, arg_pos, feat);
                            arg_idx += 1;
                        }
                        return if arg_pos < toks.len() { arg_pos + 1 } else { arg_pos };
                    }
                    "fp" => feat.has_fp = true,
                    "abs" => feat.has_int = true,
                    "_" => {
                        if matches!(
                            toks.get(pos + 2),
                            Some(Tok::Atom("extract" | "zero_extend" | "sign_extend"))
                        ) {
                            feat.has_bv = true;
                        }
                    }
                    _ => {}
                }
            }
            let mut i = pos + 1;
            while i < toks.len() && toks[i] != Tok::RParen {
                i = scan_logic_sexp(toks, i, feat);
            }
            if i < toks.len() { i + 1 } else { i }
        }
    }
}

/// Classifies the narrowest exact SMT-LIB2 logic covering all S-expressions in `parts`
/// (`QF_LIA`, `QF_NIA`, `QF_UFLIA`, `QF_UFNIA`, `QF_AUFLIA`, `QF_BV`, `QF_ABV`, `QF_FP`,
/// `QF_LRA`, `QF_NRA`, or `ALL`).
pub(super) fn classify_smt_logic(parts: &[&str]) -> &'static str {
    let mut feat = LogicFeatures::default();
    for part in parts {
        let toks = tokenize_smt(part);
        let mut i = 0usize;
        while i < toks.len() {
            i = scan_logic_sexp(&toks, i, &mut feat);
        }
    }
    if feat.has_quant || feat.has_adt || feat.has_seq || feat.has_str || feat.has_const_arr {
        return "ALL";
    }
    if feat.has_fp {
        return if !feat.has_int && !feat.has_real && !feat.has_arr && !feat.has_uf && !feat.has_bv {
            "QF_FP"
        } else {
            "ALL"
        };
    }
    if feat.has_bv {
        return if !feat.has_int && !feat.has_real && !feat.has_uf {
            if feat.has_arr { "QF_ABV" } else { "QF_BV" }
        } else {
            "ALL"
        };
    }
    if feat.has_real {
        return if feat.has_int || feat.has_arr || feat.has_uf {
            "ALL"
        } else if feat.has_nia {
            "QF_NRA"
        } else {
            "QF_LRA"
        };
    }
    match (feat.has_arr, feat.has_uf, feat.has_nia) {
        (false, false, false) => "QF_LIA",
        (false, false, true) => "QF_NIA",
        (false, true, false) => "QF_UFLIA",
        (false, true, true) => "QF_UFNIA",
        (true, _, false) => "QF_AUFLIA",
        (true, _, true) => "ALL",
    }
}

/// Parses an SMT-LIB2 integer constant literal (`0`, `42`, `(- 5)`) into an exact `i128`.
fn parse_smt_int_literal(s: &str) -> Option<i128> {
    let t = s.trim();
    if t.is_empty() {
        return None;
    }
    if t.bytes().all(|b| b.is_ascii_digit()) {
        return t.parse::<i128>().ok();
    }
    if let Some(parts) = split_top_level_sexp(t)
        && parts.len() == 2
        && parts[0] == "-"
        && parts[1].trim().bytes().all(|b| b.is_ascii_digit())
    {
        return parts[1].trim().parse::<i128>().ok().and_then(i128::checked_neg);
    }
    None
}

/// Checks whether an SMT-LIB2 token/S-expression is an integer constant literal (`0`, `42`, `(- 5)`).
fn is_smt_int_literal(s: &str) -> bool {
    parse_smt_int_literal(s).is_some()
}

/// Recursively collects strictly linear additive terms (`+` and `-` only) from `expr`.
/// Returns `Err(())` immediately if `expr` contains any non-additive operator (`*`, `div`, `mod`,
/// `rem`, `abs`, `ite`, `select`, `bvand`, `int2bv`, pure-fn call, etc.) so we fail closed.
fn collect_strict_additive_terms(
    expr: &str,
    sign: i8,
    counts: &mut BTreeMap<String, (usize, i8)>,
) -> Result<(), ()> {
    let s = expr.trim();
    if s.is_empty() {
        return Err(());
    }
    if is_smt_int_literal(s) {
        return Ok(());
    }
    if s.starts_with('(') {
        let parts = split_top_level_sexp(s).ok_or(())?;
        if parts.is_empty() {
            return Err(());
        }
        match parts[0] {
            "+" if parts.len() >= 2 => {
                for &arg in &parts[1..] {
                    collect_strict_additive_terms(arg, sign, counts)?;
                }
                Ok(())
            }
            "-" if parts.len() == 2 => collect_strict_additive_terms(parts[1], -sign, counts),
            "-" if parts.len() >= 3 => {
                collect_strict_additive_terms(parts[1], sign, counts)?;
                for &arg in &parts[2..] {
                    collect_strict_additive_terms(arg, -sign, counts)?;
                }
                Ok(())
            }
            _ => Err(()),
        }
    } else {
        let e = counts.entry(s.to_string()).or_insert((0, sign));
        e.0 += 1;
        Ok(())
    }
}

/// Tightens `[eff_lo, eff_hi]` from a premise mentioning `sym` if and only if every conjunct
/// mentioning `sym` is a simple constant-literal inequality (`>=`, `>`, `<=`, `<`).
/// Returns `false` (fail-closed) on any equality, relational constraint, disjunction, negation,
/// quantifier, array select, function call, or overflow.
fn absorb_const_literal_bounds(
    premise: &str,
    sym: &str,
    declared_user_syms: &BTreeSet<String>,
    eff_lo: &mut Option<i128>,
    eff_hi: &mut Option<i128>,
) -> bool {
    let Some(parts) = split_top_level_sexp(premise) else {
        return false;
    };
    if parts.is_empty() {
        return false;
    }
    if parts[0] == "and" && parts.len() >= 2 {
        for &sub in &parts[1..] {
            if !sub.contains(sym) {
                continue;
            }
            let mut sub_free = BTreeSet::new();
            collect_free_coi_symbols(sub, declared_user_syms, &mut sub_free);
            if !sub_free.contains(sym) {
                continue;
            }
            if !absorb_const_literal_bounds(sub, sym, declared_user_syms, eff_lo, eff_hi) {
                return false;
            }
        }
        return true;
    }
    if parts.len() != 3 {
        return false;
    }
    let op = parts[0];
    let lhs = parts[1].trim();
    let rhs = parts[2].trim();
    let tighten_lo = |cur: &mut Option<i128>, bound: i128| {
        *cur = Some(match *cur {
            Some(prev) => prev.max(bound),
            None => bound,
        });
    };
    let tighten_hi = |cur: &mut Option<i128>, bound: i128| {
        *cur = Some(match *cur {
            Some(prev) => prev.min(bound),
            None => bound,
        });
    };
    if lhs == sym
        && let Some(c) = parse_smt_int_literal(rhs)
    {
        match op {
            ">=" => {
                tighten_lo(eff_lo, c);
                true
            }
            ">" => {
                let Some(b) = c.checked_add(1) else {
                    return false;
                };
                tighten_lo(eff_lo, b);
                true
            }
            "<=" => {
                tighten_hi(eff_hi, c);
                true
            }
            "<" => {
                let Some(b) = c.checked_sub(1) else {
                    return false;
                };
                tighten_hi(eff_hi, b);
                true
            }
            _ => false,
        }
    } else if rhs == sym
        && let Some(c) = parse_smt_int_literal(lhs)
    {
        match op {
            "<=" => {
                tighten_lo(eff_lo, c);
                true
            }
            "<" => {
                let Some(b) = c.checked_add(1) else {
                    return false;
                };
                tighten_lo(eff_lo, b);
                true
            }
            ">=" => {
                tighten_hi(eff_hi, c);
                true
            }
            ">" => {
                let Some(b) = c.checked_sub(1) else {
                    return false;
                };
                tighten_hi(eff_hi, b);
                true
            }
            _ => false,
        }
    } else {
        false
    }
}

enum OptGoalBounds<'a> {
    /// `(and (>= E lo) (<= E hi))` with integer literals `lo <= hi`.
    ClosedRange { lo: i128, hi: i128 },
    /// `(and (>= E 0) (< E upper_expr))` (list/span bounds check).
    IndexBounds {
        upper_expr: &'a str,
        upper_is_len_sym: bool,
    },
}

/// Sound pre-screen for strictly optimization-only speculative bounds/range SMT queries (`T4`):
///
/// Returns `true` ONLY when:
/// 1. `q.opt_only_prescreen && q.speculative && !q.need_model && !is_proof_recording()`
///    (NEVER fires on mandatory `requires`/`ensures`/`assert`/refinements/casts/invariants/`@verify.checkfree`/`pending_oob_diag`!).
/// 2. `goal_smt` has the exact two-sided bounds shape `(and (>= E 0) (< E L))` or
///    `(and (>= E lo) (<= E hi))` where `E` is a strictly additive linear combination (`+`/`-` only).
/// 3. Some `SmtSort::Int` symbol `sym` (NOT in `adt_vars`, `pure_fns`, `const_ints`) occurs with
///    multiplicity `1` in `E`, does NOT occur in `L`, and in `q.premises` is constrained ONLY by
///    constant-literal inequalities yielding a non-empty interval `[eff_lo, eff_hi]` (intersected
///    with any `int_var_kinds`/`uint64_vars` scalar domain) whose width strictly exceeds the goal's
///    target interval (or whose endpoints fall outside the target when `E == sym`), making the
///    bounds goal mathematically unprovable on any reachable path.
pub(super) fn opt_only_goal_has_unconstrained_int_symbol(q: &SmtQuery, goal_smt: &str) -> bool {
    if !q.opt_only_prescreen || !q.speculative || q.need_model || is_proof_recording() {
        return false;
    }
    if q.premises
        .iter()
        .any(|p| p.trim() == "false" || p.trim() == "(not true)")
    {
        return false;
    }
    let Some(and_parts) = split_top_level_sexp(goal_smt) else {
        return false;
    };
    if and_parts.len() != 3 || and_parts[0] != "and" {
        return false;
    }
    let Some(lhs_parts) = split_top_level_sexp(and_parts[1]) else {
        return false;
    };
    let Some(rhs_parts) = split_top_level_sexp(and_parts[2]) else {
        return false;
    };
    if lhs_parts.len() != 3 || rhs_parts.len() != 3 || lhs_parts[0] != ">=" {
        return false;
    }
    let expr_l = lhs_parts[1].trim();
    let lo_s = lhs_parts[2].trim();
    let expr_r = rhs_parts[1].trim();
    let hi_s = rhs_parts[2].trim();
    if expr_l != expr_r {
        return false;
    }
    let Some(goal_lo) = parse_smt_int_literal(lo_s) else {
        return false;
    };
    let goal_bounds = match rhs_parts[0] {
        "<" if goal_lo == 0 => OptGoalBounds::IndexBounds {
            upper_expr: hi_s,
            upper_is_len_sym: hi_s.starts_with("__len__") && !hi_s.contains(' '),
        },
        "<=" => {
            let Some(goal_hi) = parse_smt_int_literal(hi_s) else {
                return false;
            };
            if goal_lo > goal_hi {
                return false;
            }
            OptGoalBounds::ClosedRange {
                lo: goal_lo,
                hi: goal_hi,
            }
        }
        _ => return false,
    };

    let mut term_counts: BTreeMap<String, (usize, i8)> = BTreeMap::new();
    if collect_strict_additive_terms(expr_l, 1, &mut term_counts).is_err() {
        return false;
    }
    if term_counts.is_empty() {
        return false;
    }

    let mut declared_user_syms: BTreeSet<String> = BTreeSet::new();
    let mut candidate_int_domains: BTreeMap<String, (Option<i128>, Option<i128>)> =
        BTreeMap::new();
    for (k, &sort) in &q.vars {
        let sym = smt_ident(k);
        declared_user_syms.insert(sym.clone());
        if sort == SmtSort::Int
            && !q.adt_vars.contains_key(k)
            && !q.pure_fns.contains_key(k)
            && !q.const_ints.contains_key(k)
        {
            let dom = if let Some(&sk) = q.int_var_kinds.get(k) {
                (sk.min_i128(), sk.max_i128())
            } else if q.uint64_vars.contains(k) {
                (Some(0), Some(u64::MAX as i128))
            } else {
                (None, None)
            };
            candidate_int_domains.insert(sym, dom);
        }
    }
    for k in q.adt_vars.keys() {
        declared_user_syms.insert(smt_ident(k));
    }
    for k in q.pure_fns.keys() {
        declared_user_syms.insert(smt_ident(k));
    }
    for k in q.const_ints.keys() {
        declared_user_syms.insert(smt_ident(k));
    }

    let mut upper_syms: BTreeSet<String> = BTreeSet::new();
    if let OptGoalBounds::IndexBounds { upper_expr, .. } = goal_bounds {
        collect_free_coi_symbols(upper_expr, &declared_user_syms, &mut upper_syms);
    }

    for (sym, &(count, _sign)) in &term_counts {
        let Some(&(mut eff_lo, mut eff_hi)) = candidate_int_domains.get(sym) else {
            continue;
        };
        if count != 1 || upper_syms.contains(sym) {
            continue;
        }
        let mut has_other = false;
        for p in &q.premises {
            if !p.contains(sym.as_str()) {
                continue;
            }
            let mut p_free = BTreeSet::new();
            collect_free_coi_symbols(p, &declared_user_syms, &mut p_free);
            if !p_free.contains(sym) {
                continue;
            }
            if !absorb_const_literal_bounds(
                p,
                sym,
                &declared_user_syms,
                &mut eff_lo,
                &mut eff_hi,
            ) {
                has_other = true;
                break;
            }
        }
        if has_other {
            continue;
        }
        let (Some(lo), Some(hi)) = (eff_lo, eff_hi) else {
            // Unbounded in at least one direction -> cannot fit any bounded target interval.
            return true;
        };
        if lo > hi {
            // Contradictory literal bounds on `sym` itself -> fail closed.
            continue;
        }
        let Some(sym_span) = hi.checked_sub(lo) else {
            return true;
        };
        match goal_bounds {
            OptGoalBounds::ClosedRange { lo: g_lo, hi: g_hi } => {
                if let Some(goal_span) = g_hi.checked_sub(g_lo)
                    && sym_span > goal_span
                {
                    return true;
                }
                if expr_l == sym.as_str() && (lo < g_lo || hi > g_hi) {
                    return true;
                }
            }
            OptGoalBounds::IndexBounds { upper_is_len_sym, .. } => {
                if upper_is_len_sym && sym_span >= i64::MAX as i128 {
                    return true;
                }
                if expr_l == sym.as_str() && lo < 0 {
                    return true;
                }
            }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn classify_logic_distinguishes_linear_nonlinear_array_bv_and_quant() {
        assert_eq!(
            classify_smt_logic(&[
                "(declare-const x Int)\n(assert (>= x 0))\n(assert (= (* 8 x) (+ x (* (- 7) (- x)))))",
                "(>= (div x 2) 0)"
            ]),
            "QF_LIA"
        );
        assert_eq!(
            classify_smt_logic(&["(declare-const x Int)\n(declare-const y Int)", "(>= (* x y) 0)"]),
            "QF_NIA"
        );
        assert_eq!(
            classify_smt_logic(&["(declare-const x Int)\n(declare-const y Int)", "(= (div x y) 0)"]),
            "QF_NIA"
        );
        assert_eq!(
            classify_smt_logic(&[
                "(declare-const a (Array Int Int))\n(declare-const i Int)",
                "(= (select (store a i 1) i) 1)"
            ]),
            "QF_AUFLIA"
        );
        assert_eq!(
            classify_smt_logic(&[
                "(declare-const x (_ BitVec 64))",
                "(= (bvand x #x00000000000000ff) (bvand x #x00000000000000ff))"
            ]),
            "QF_BV"
        );
        assert_eq!(
            classify_smt_logic(&[
                "(declare-const x Int)",
                "(= (bv2int (bvand ((_ int2bv 64) x) ((_ int2bv 64) 255))) 0)"
            ]),
            "ALL"
        );
        assert_eq!(
            classify_smt_logic(&[
                "(declare-const x Int)\n(assert (forall ((i Int)) (>= i 0)))",
                "(>= x 0)"
            ]),
            "ALL"
        );
    }

    #[test]
    fn coi_slices_disconnected_bitwise_premises_and_keeps_const_contradiction() {
        let mut q = SmtQuery::new(BTreeMap::new());
        q.declare_int("i");
        q.declare_int("n");
        q.declare_int("v0");
        q.declare_int("v1");
        q.premises.push("(>= i 0)".into());
        q.premises.push("(< i n)".into());
        // Unrelated bitwise premises sharing `int2bv` / `bvxor` must NOT connect to `i`/`n`!
        q.premises.push("(= v0 (bv2int (bvxor ((_ int2bv 64) v1) #x00000000000000ff)))".into());
        q.goal = "(and (>= i 0) (< i n))".into();
        let sliced = cone_of_influence_premises_for_goals(&q, &[&q.goal], false, &BTreeSet::new());
        assert_eq!(sliced.len(), 2, "unrelated bitwise premise must be sliced: {:?}", sliced);
        assert!(!sliced.iter().any(|p| p.contains("bvxor")));

        // 0-symbol constant contradiction `false` MUST be retained!
        q.premises.push("false".into());
        let sliced_c = cone_of_influence_premises_for_goals(&q, &[&q.goal], false, &BTreeSet::new());
        assert!(sliced_c.iter().any(|p| p == "false"));
    }

    #[test]
    fn coi_ignores_quantifier_bound_dummy_var_collisions() {
        let mut q = SmtQuery::new(BTreeMap::new());
        q.declare_int("i");
        q.declare_int("n");
        q.declare_int_array("arr_b");
        q.premises.push("(>= i 0)".into());
        q.premises.push("(< i n)".into());
        // Uses dummy bound var `i` inside `forall`, but refers only to unrelated `arr_b`!
        q.premises.push("(forall ((i Int)) (>= (select arr_b i) 0))".into());
        q.goal = "(>= i 0)".into();
        let sliced = cone_of_influence_premises_for_goals(&q, &[&q.goal], false, &BTreeSet::new());
        assert!(
            !sliced.iter().any(|p| p.contains("arr_b")),
            "unrelated forall binding dummy `i` must not connect to free var `i`: {:?}",
            sliced
        );
    }

    #[test]
    fn coi_preserves_user_vars_named_rem_map_or_fp() {
        let mut q = SmtQuery::new(BTreeMap::new());
        q.declare_int("rem");
        q.declare_int("fp");
        q.declare_int("n");
        q.declare_int("unrelated");
        q.premises.push("(= rem (- n 8))".into());
        q.premises.push("(>= rem 7)".into());
        q.premises.push("(= fp (+ rem 1))".into());
        q.premises.push("(= unrelated 99)".into());
        q.goal = "(>= fp 8)".into();
        let sliced = cone_of_influence_premises_for_goals(&q, &[&q.goal], false, &BTreeSet::new());
        assert_eq!(sliced.len(), 3, "user vars `rem` and `fp` must link COI: {:?}", sliced);
        assert!(!sliced.iter().any(|p| p.contains("unrelated")));
        assert_eq!(
            classify_smt_logic(&[
                "(declare-const fp Int)\n(declare-const rem Int)\n(assert (>= fp rem))",
                "(>= fp 0)"
            ]),
            "QF_LIA"
        );
    }

    #[test]
    fn coi_prunes_dead_let_definitions_sharing_rhs_vars() {
        let mut q = SmtQuery::new(BTreeMap::new());
        q.declare_int("count");
        q.declare_int("half");
        q.declare_int("root");
        q.premises.push("(> count 0)".into());
        q.premises.push("(= half (div count 2))".into());
        q.premises.push("(and (>= root 0) (< root count))".into());
        q.goal = "(< root count)".into();
        let sliced = cone_of_influence_premises_for_goals(&q, &[&q.goal], false, &BTreeSet::new());
        assert!(
            !sliced.iter().any(|p| p.contains("half")),
            "dead definition `(= half (div count 2))` must be pruned even though `count` is live: {:?}",
            sliced
        );
    }

    #[test]
    fn coi_abstracts_fp_guarded_non_fp_ite_to_pure_qf_lia() {
        // Regression for DEF-184 (`std.math.linalg::lu_solve` `piv_row` inductive step):
        // FP-guarded `(= piv_row (ite (fp.gt v piv_abs_prev) r piv_row_prev))` must abstract to
        // `(or (= piv_row r) (= piv_row piv_row_prev))` so COI drops IEEE-754 `to_fp`/`fp.gt`
        // + nonlinear `(* n n)` and discharges in pure `QF_LIA`.
        let mut q = SmtQuery::new(BTreeMap::new());
        q.declare_int("col");
        q.declare_int("n");
        q.declare_int("r_prev");
        q.declare_int("r");
        q.declare_int("piv_row_prev");
        q.declare_int("piv_row");
        q.declare_int("__len__a");
        q.declare_f64("v");
        q.declare_f64("piv_abs_prev");
        q.declare_f64("piv_abs");
        q.premises.push("(= __len__a (* n n))".into());
        q.premises.push("(>= col 0)".into());
        q.premises.push("(< col n)".into());
        q.premises.push("(and (>= r_prev (+ col 1)) (< r_prev n))".into());
        q.premises.push("(and (>= piv_row_prev col) (< piv_row_prev n))".into());
        q.premises
            .push("(= v ((_ to_fp 11 53) RNE (to_real (* r_prev n))))".into());
        q.premises
            .push("(= piv_abs (ite (fp.gt v piv_abs_prev) v piv_abs_prev))".into());
        q.premises
            .push("(= piv_row (ite (fp.gt v piv_abs_prev) r_prev piv_row_prev))".into());
        q.premises.push("(= r (+ r_prev 1))".into());
        q.goal = "(and (>= r (+ col 1)) (<= r n) (>= piv_row col) (< piv_row n))".into();

        let fp_syms = q.collect_fp_symbols();
        let coi = cone_of_influence_premises_for_goals_ex(&q, &[&q.goal], true, &fp_syms);
        assert!(coi.weakened);
        assert!(coi.lossy_connected);
        let sliced = coi.premises;
        assert!(
            sliced.iter().any(|p| p == "(or (= piv_row r_prev) (= piv_row piv_row_prev))"),
            "expected abstracted disjunction for piv_row, got {:?}",
            sliced
        );
        assert!(
            !sliced.iter().any(|p| p.contains("fp.") || p.contains("to_fp") || p.contains("(* ")),
            "expected zero FP/NIA premises after COI abstraction, got {:?}",
            sliced
        );
        let mut fast = q.clone();
        fast.premises = sliced;
        let smt = fast.render_smtlib().expect("render abstracted QF_LIA script");
        assert!(
            smt.starts_with("(set-logic QF_LIA)\n"),
            "expected pure QF_LIA logic for lu_solve piv_row step, got:\n{}",
            smt
        );
        #[cfg(not(target_arch = "wasm32"))]
        assert_eq!(q.solve(), SmtOutcome::Proved);

        // A goal completely disconnected from FP premises (`ndig` vs `d * scale`) MUST report
        // `lossy_connected == false` so speculative checks skip redundant full-FP Z3 fallback.
        let mut disconn = SmtQuery::new(BTreeMap::new());
        disconn.declare_f64("d");
        disconn.declare_f64("scale");
        disconn.declare_int("sig");
        disconn.declare_int("prec");
        disconn.declare_int("ndig");
        disconn.premises.push(
            "(= sig (bv2nat ((_ fp.to_ubv 64) RTZ (fp.mul RNE d scale))))".into(),
        );
        disconn.premises.push("(= ndig prec)".into());
        disconn.goal = "(>= ndig 0)".into();
        let disconn_fp = disconn.collect_fp_symbols();
        let disconn_coi =
            cone_of_influence_premises_for_goals_ex(&disconn, &[&disconn.goal], true, &disconn_fp);
        assert!(disconn_coi.weakened);
        assert!(!disconn_coi.lossy_connected);
        assert_eq!(disconn_coi.premises, vec!["(= ndig prec)".to_string()]);

        // Edge cases for `split_top_level_sexp`: unbalanced `)` must return `None` without hanging,
        // and SMT-LIB2 `|...|` quoted symbols containing `)` or `"` must balance cleanly.
        assert_eq!(split_top_level_sexp("(a ) b)"), None);
        assert_eq!(split_top_level_sexp("(a |unclosed)"), None);
        assert_eq!(
            split_top_level_sexp("(= |a)b| (ite c |x\"y| z))"),
            Some(vec!["=", "|a)b|", "(ite c |x\"y| z)"])
        );
    }

    #[test]
    fn opt_only_prescreen_skips_unconstrained_and_one_sided_int_hints_and_fails_closed_otherwise() {
        let mk_opt_query = || {
            let mut q = SmtQuery::new(BTreeMap::new());
            q.declare_int("idx");
            q.declare_int("off");
            q.declare_int("__len__xs");
            q.speculative = true;
            q.opt_only_prescreen = true;
            q.need_model = false;
            q
        };

        // 1. Completely unconstrained `idx` in BCE goal `(and (>= idx 0) (< idx __len__xs))` -> SKIP.
        let q_unconstrained = mk_opt_query();
        let bce_goal = "(and (>= idx 0) (< idx __len__xs))";
        assert!(opt_only_goal_has_unconstrained_int_symbol(&q_unconstrained, bce_goal));

        // 2. One-sided lower-bounded `idx` (`>= idx 0` only) -> still unbounded above -> SKIP.
        let mut q_lower_only = mk_opt_query();
        q_lower_only.premises.push("(>= idx 0)".into());
        assert!(opt_only_goal_has_unconstrained_int_symbol(&q_lower_only, bce_goal));

        // 3. Additive combination `(+ idx off)` with unconstrained `off` -> SKIP.
        let mut q_add = mk_opt_query();
        q_add.premises.push("(>= idx 0)".into());
        q_add.premises.push("(< idx __len__xs)".into());
        let add_goal = "(and (>= (+ idx off) 0) (< (+ idx off) __len__xs))";
        assert!(opt_only_goal_has_unconstrained_int_symbol(&q_add, add_goal));

        // 4. Speculative narrow range check `(and (>= idx (- 128)) (<= idx 127))` with one-sided
        //    upper bound `(<= idx 127)` -> unbounded below -> SKIP.
        let mut q_range = mk_opt_query();
        q_range.premises.push("(<= idx 127)".into());
        let range_goal = "(and (>= idx (- 128)) (<= idx 127))";
        assert!(opt_only_goal_has_unconstrained_int_symbol(&q_range, range_goal));

        // --- Fail-closed negative controls ---

        // 5. Mandatory obligation (`opt_only_prescreen = false` OR `speculative = false` OR `need_model = true`):
        //    NEVER skip!
        let mut q_mandatory = mk_opt_query();
        q_mandatory.opt_only_prescreen = false;
        assert!(!opt_only_goal_has_unconstrained_int_symbol(&q_mandatory, bce_goal));

        let mut q_non_spec = mk_opt_query();
        q_non_spec.speculative = false;
        assert!(!opt_only_goal_has_unconstrained_int_symbol(&q_non_spec, bce_goal));

        let mut q_model = mk_opt_query();
        q_model.need_model = true;
        assert!(!opt_only_goal_has_unconstrained_int_symbol(&q_model, bce_goal));

        // 6. Narrow/unsigned int (`int_var_kinds` or `uint64_vars`):
        //    - `U8` (`[0, 255]`) fits `[0, 300]` and `< __len__xs` (span 255 < i64::MAX) -> FAIL CLOSED (`false`).
        //    - `U8` (`[0, 255]`) cast to `I8` (`[-128, 127]`, `hi=255 > 127`) -> unprovable (`true`).
        //    - `U64` (`[0, u64::MAX]`, span > i64::MAX) in `< __len__xs` -> unprovable (`true`),
        //      and `I64` (`[i64::MIN, i64::MAX]`) cast to `U32` (`[0, 4294967295]`) -> unprovable (`true`).
        let mut q_u8 = mk_opt_query();
        q_u8.set_int_var_kind("idx", taut_syntax::ScalarKind::U8);
        assert!(!opt_only_goal_has_unconstrained_int_symbol(
            &q_u8,
            "(and (>= idx 0) (<= idx 300))"
        ));
        assert!(!opt_only_goal_has_unconstrained_int_symbol(&q_u8, bce_goal));
        assert!(opt_only_goal_has_unconstrained_int_symbol(&q_u8, range_goal));

        let mut q_u64 = mk_opt_query();
        q_u64.uint64_vars.insert("idx".into());
        assert!(opt_only_goal_has_unconstrained_int_symbol(&q_u64, bce_goal));

        let mut q_i64_to_u32 = mk_opt_query();
        q_i64_to_u32.premises.push("(>= idx (- 9223372036854775808))".into());
        q_i64_to_u32.premises.push("(<= idx 9223372036854775807)".into());
        assert!(opt_only_goal_has_unconstrained_int_symbol(
            &q_i64_to_u32,
            "(and (>= idx 0) (<= idx 4294967295))"
        ));

        // 7. Compile-time constant (`const_ints`) -> NEVER skip!
        let mut q_const = mk_opt_query();
        q_const.const_ints = std::sync::Arc::new(BTreeMap::from([("idx".into(), 0)]));
        assert!(!opt_only_goal_has_unconstrained_int_symbol(&q_const, range_goal));

        // 8. Relational premise `(< idx __len__xs)` OR both-sided literal bounds -> NEVER skip!
        let mut q_rel = mk_opt_query();
        q_rel.premises.push("(>= idx 0)".into());
        q_rel.premises.push("(< idx __len__xs)".into());
        assert!(!opt_only_goal_has_unconstrained_int_symbol(&q_rel, bce_goal));

        let mut q_two_sided = mk_opt_query();
        q_two_sided.premises.push("(>= idx 0)".into());
        q_two_sided.premises.push("(<= idx 100)".into());
        assert!(!opt_only_goal_has_unconstrained_int_symbol(&q_two_sided, range_goal));

        // 9. Self-cancelling `(- idx idx)` (multiplicity 2), `idx` in upper bound `(+ idx 1)`,
        //    and non-additive operators (`mod`, `div`, `*`, `ite`) -> NEVER skip!
        assert!(!opt_only_goal_has_unconstrained_int_symbol(
            &q_unconstrained,
            "(and (>= (- idx idx) 0) (<= (- idx idx) 127))"
        ));
        assert!(!opt_only_goal_has_unconstrained_int_symbol(
            &q_unconstrained,
            "(and (>= idx 0) (< idx (+ idx 1)))"
        ));
        assert!(!opt_only_goal_has_unconstrained_int_symbol(
            &q_unconstrained,
            "(and (>= (mod idx 16) 0) (< (mod idx 16) __len__xs))"
        ));

        // 10. Explicit `false` premise -> NEVER skip!
        let mut q_false = mk_opt_query();
        q_false.premises.push("false".into());
        assert!(!opt_only_goal_has_unconstrained_int_symbol(&q_false, bce_goal));
    }
}
