//! Sound bounded ground-instantiation for top-level `:pattern`-guarded `(assert (forall ...))`
//! axioms (e.g. Stage-1 `auto_opaque` contract summaries) routed to `taut-lean`'s certified solver.
//!
//! ## Fail-Closed Soundness Contract
//! Let `Φ_orig = Γ ∧ (∀p_1..p_k. ψ(p_1..p_k)) ∧ ¬G`.
//! Replacing each top-level universal axiom `(assert (forall ((p_1 S_1)...) (! ψ :pattern ((f p_1...)))))`
//! with a finite conjunction of well-typed, capture-free ground instances
//! `(assert (let ((p_1 a_1) ... (p_k a_k)) ψ))` yields a strictly weaker formula `Φ_ground`
//! (`Φ_orig ⊨ Φ_ground`):
//! - **`UNSAT(Φ_ground)` (certified by `taut-lean`) ⟹ `UNSAT(Φ_orig)` (`SmtOutcome::Proved`)**:
//!   100% mathematically sound!
//! - **`SAT(Φ_ground)` ⇏ `SAT(Φ_orig)`**: callers MUST NEVER accept `Sat` from
//!   [`PreparedTautLeanScript::WeakenedUnsatOnly`] as a `Counterexample` — they MUST fail closed
//!   to Z3 fallback (in `Auto`) or `Unknown` (in strict `TautLean`).

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

const MAX_SEXPR_DEPTH: usize = 128;
const MAX_GROUND_INSTANCES: usize = 32;
const MAX_GROUND_ADDED_BYTES: usize = 32_768;
const MAX_ARG_TERM_BYTES: usize = 1_024;
const MAX_DEF_EXPAND_DEPTH: usize = 2;

/// Prepared SMT-LIB2 script for `taut-lean` dispatch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum PreparedTautLeanScript<'a> {
    /// Original quantifier-free script: both `Unsat` and `Sat` outcomes are exact.
    Exact(&'a str),
    /// Soundly weakened ground-instantiated script derived from top-level `:pattern`-guarded
    /// `(assert (forall ...))` axioms: ONLY certified `Unsat` is sound (`SmtOutcome::Proved`);
    /// `Sat` MUST be discarded (fail-closed fallback to Z3 / `Unknown`).
    WeakenedUnsatOnly(String),
}

#[derive(Debug)]
enum SExpr {
    Atom(Range<usize>),
    List(Range<usize>, Vec<SExpr>),
}

impl SExpr {
    fn range(&self) -> Range<usize> {
        match self {
            SExpr::Atom(r) | SExpr::List(r, _) => r.clone(),
        }
    }

    fn text<'a>(&self, src: &'a str) -> &'a str {
        &src[self.range()]
    }

    fn as_atom<'a>(&self, src: &'a str) -> Option<&'a str> {
        match self {
            SExpr::Atom(r) => Some(&src[r.clone()]),
            SExpr::List(_, _) => None,
        }
    }

    fn as_list(&self) -> Option<&[SExpr]> {
        match self {
            SExpr::List(_, items) => Some(items.as_slice()),
            SExpr::Atom(_) => None,
        }
    }
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws_and_comments(&mut self) {
        let n = self.bytes.len();
        while self.pos < n {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\n' | b'\r' => self.pos += 1,
                b';' => {
                    while self.pos < n && self.bytes[self.pos] != b'\n' {
                        self.pos += 1;
                    }
                }
                _ => break,
            }
        }
    }

    fn parse_all(&mut self) -> Option<Vec<SExpr>> {
        let mut out = Vec::new();
        loop {
            self.skip_ws_and_comments();
            if self.pos >= self.bytes.len() {
                return Some(out);
            }
            out.push(self.parse_sexpr(0)?);
        }
    }

    fn parse_sexpr(&mut self, depth: usize) -> Option<SExpr> {
        if depth > MAX_SEXPR_DEPTH {
            return None;
        }
        self.skip_ws_and_comments();
        let n = self.bytes.len();
        if self.pos >= n {
            return None;
        }
        match self.bytes[self.pos] {
            b'(' => {
                let start = self.pos;
                self.pos += 1;
                let mut items = Vec::new();
                loop {
                    self.skip_ws_and_comments();
                    if self.pos >= n {
                        return None;
                    }
                    if self.bytes[self.pos] == b')' {
                        self.pos += 1;
                        return Some(SExpr::List(start..self.pos, items));
                    }
                    items.push(self.parse_sexpr(depth + 1)?);
                }
            }
            b')' => None,
            b'"' => {
                let start = self.pos;
                self.pos += 1;
                while self.pos < n {
                    if self.bytes[self.pos] == b'"' {
                        if self.pos + 1 < n && self.bytes[self.pos + 1] == b'"' {
                            self.pos += 2;
                        } else {
                            self.pos += 1;
                            return Some(SExpr::Atom(start..self.pos));
                        }
                    } else {
                        self.pos += 1;
                    }
                }
                None
            }
            b'|' => {
                let start = self.pos;
                self.pos += 1;
                while self.pos < n {
                    if self.bytes[self.pos] == b'|' {
                        self.pos += 1;
                        return Some(SExpr::Atom(start..self.pos));
                    }
                    self.pos += 1;
                }
                None
            }
            _ => {
                let start = self.pos;
                while self.pos < n
                    && !matches!(
                        self.bytes[self.pos],
                        b' ' | b'\t' | b'\n' | b'\r' | b'(' | b')' | b';' | b'"' | b'|'
                    )
                {
                    self.pos += 1;
                }
                Some(SExpr::Atom(start..self.pos))
            }
        }
    }
}

fn contains_quantifier_atom(expr: &SExpr, src: &str) -> bool {
    match expr {
        SExpr::Atom(r) => matches!(&src[r.clone()], "forall" | "exists"),
        SExpr::List(_, items) => items.iter().any(|it| contains_quantifier_atom(it, src)),
    }
}

fn normalize_sort_tokens(expr: &SExpr, src: &str) -> String {
    match expr {
        SExpr::Atom(r) => src[r.clone()].to_string(),
        SExpr::List(_, items) => {
            let parts: Vec<String> = items
                .iter()
                .map(|it| normalize_sort_tokens(it, src))
                .collect();
            format!("({})", parts.join(" "))
        }
    }
}

fn is_reserved_trigger_head(head: &str) -> bool {
    matches!(
        head,
        "let"
            | "forall"
            | "exists"
            | "!"
            | "as"
            | "_"
            | "and"
            | "or"
            | "not"
            | "=>"
            | "="
            | "ite"
            | "distinct"
            | "xor"
            | "+"
            | "-"
            | "*"
            | "div"
            | "mod"
            | "abs"
            | "<"
            | "<="
            | ">"
            | ">="
            | "select"
            | "store"
    )
}

struct PatternAxiom<'a> {
    /// Bound parameter names in binder order (`p_0 .. p_{k-1}`).
    params: Vec<&'a str>,
    /// Trigger function symbol `f` (verified against a matching `(declare-fun f ...)`).
    trigger_fn: &'a str,
    /// Maps trigger argument position `j` -> index in `params` (`0..k`).
    trigger_arg_to_param: Vec<usize>,
    /// Verbatim SMT-LIB2 slice of the quantifier body (quantifier-free).
    body_src: &'a str,
}

struct DefineFunInfo<'c, 's> {
    params: Vec<&'s str>,
    body: &'c SExpr,
}

/// Parses a top-level `(assert (forall ((p_0 S_0)...) (! BODY :pattern ((f v_0...)))))` axiom.
/// Fails closed (`None`) unless:
/// - `f` is declared via `(declare-fun f (S'_0...) R)` with matching arity & parameter sorts,
/// - `v_0..v_{k-1}` is a bijection onto the distinct bound variables `p_0..p_{k-1}`,
/// - `BODY` is strictly quantifier-free.
fn try_parse_pattern_axiom<'a>(
    cmd: &SExpr,
    src: &'a str,
    declared_funs: &BTreeMap<&'a str, Vec<String>>,
) -> Option<PatternAxiom<'a>> {
    let items = cmd.as_list()?;
    if items.len() != 2 || items[0].as_atom(src)? != "assert" {
        return None;
    }
    let forall_items = items[1].as_list()?;
    if forall_items.len() != 3 || forall_items[0].as_atom(src)? != "forall" {
        return None;
    }
    let binding_list = forall_items[1].as_list()?;
    if binding_list.is_empty() {
        return None;
    }

    let mut params: Vec<&'a str> = Vec::with_capacity(binding_list.len());
    let mut param_sorts: Vec<String> = Vec::with_capacity(binding_list.len());
    let mut param_index: BTreeMap<&'a str, usize> = BTreeMap::new();
    for (idx, b) in binding_list.iter().enumerate() {
        let pair = b.as_list()?;
        if pair.len() != 2 {
            return None;
        }
        let pname = pair[0].as_atom(src)?;
        if param_index.insert(pname, idx).is_some() {
            return None; // duplicate binder name
        }
        params.push(pname);
        param_sorts.push(normalize_sort_tokens(&pair[1], src));
    }

    let annot = forall_items[2].as_list()?;
    if annot.len() < 4 || annot[0].as_atom(src)? != "!" || (annot.len() - 2) % 2 != 0 {
        return None;
    }
    let body = &annot[1];
    if contains_quantifier_atom(body, src) {
        return None;
    }

    // Locate `:pattern ((f v_0 ... v_{k-1}))` among annotation attributes.
    let mut pattern_terms: Option<&[SExpr]> = None;
    let mut ai = 2;
    while ai + 1 < annot.len() {
        if annot[ai].as_atom(src)? == ":pattern" {
            if pattern_terms.is_some() {
                return None; // multiple :pattern attributes
            }
            pattern_terms = Some(annot[ai + 1].as_list()?);
        }
        ai += 2;
    }
    let pat_list = pattern_terms?;
    if pat_list.len() != 1 {
        return None; // require single trigger term matching all bound vars
    }
    let trig = pat_list[0].as_list()?;
    if trig.len() != params.len() + 1 {
        return None;
    }
    let trigger_fn = trig[0].as_atom(src)?;
    if is_reserved_trigger_head(trigger_fn) {
        return None;
    }
    let decl_sorts = declared_funs.get(trigger_fn)?;
    if decl_sorts.len() != params.len() {
        return None;
    }

    let mut seen_params = vec![false; params.len()];
    let mut trigger_arg_to_param = Vec::with_capacity(params.len());
    for (arg_pos, arg_expr) in trig[1..].iter().enumerate() {
        let vname = arg_expr.as_atom(src)?;
        let &pidx = param_index.get(vname)?;
        if seen_params[pidx] {
            return None; // require exact bijection so every param has a unique trigger slot
        }
        if param_sorts[pidx] != decl_sorts[arg_pos] {
            return None; // exact sort agreement with (declare-fun ...)
        }
        seen_params[pidx] = true;
        trigger_arg_to_param.push(pidx);
    }

    Some(PatternAxiom {
        params,
        trigger_fn,
        trigger_arg_to_param,
        body_src: body.text(src),
    })
}

fn collect_declared_funs<'a>(cmds: &[SExpr], src: &'a str) -> BTreeMap<&'a str, Vec<String>> {
    let mut out = BTreeMap::new();
    for cmd in cmds {
        let Some(items) = cmd.as_list() else {
            continue;
        };
        if items.len() == 4
            && items[0].as_atom(src) == Some("declare-fun")
            && let Some(fname) = items[1].as_atom(src)
            && let Some(arg_sorts) = items[2].as_list()
        {
            let sorts: Vec<String> = arg_sorts
                .iter()
                .map(|s| normalize_sort_tokens(s, src))
                .collect();
            out.insert(fname, sorts);
        }
    }
    out
}

fn has_bv_int_conv(s: &str) -> bool {
    s.contains("int2bv") || s.contains("bv2nat") || s.contains("bv2int")
}

/// If `cmd` is a `(define-fun name ((p_0 Int) ...) Int|Bool body)` whose body uses `int2bv`/
/// `bv2nat`/`bv2int`, returns the sound uninterpreted abstraction `(declare-fun name (...) Ret)`
/// (or `(declare-const name Ret)` for 0-arity). Dropping a `define-fun`'s defining axiom is a
/// strict logical weakening (`Φ_orig ⊨ Φ_abs`), so `Unsat(Φ_abs)` proves `Unsat(Φ_orig)` while
/// `Sat(Φ_abs)` fails closed via [`PreparedTautLeanScript::WeakenedUnsatOnly`].
fn try_abstract_bv_conv_define_fun(cmd: &SExpr, src: &str) -> Option<String> {
    let items = cmd.as_list()?;
    if items.len() != 5 || items[0].as_atom(src)? != "define-fun" {
        return None;
    }
    let fname = items[1].as_atom(src)?;
    let param_list = items[2].as_list()?;
    let ret_sort = normalize_sort_tokens(&items[3], src);
    if ret_sort != "Int" && ret_sort != "Bool" {
        return None;
    }
    let mut param_sorts = Vec::with_capacity(param_list.len());
    for p in param_list {
        let pair = p.as_list()?;
        if pair.len() != 2 {
            return None;
        }
        let psort = normalize_sort_tokens(&pair[1], src);
        // `taut-lean`'s UF solver supports `Int` arguments returning `Int` or `Bool`.
        if psort != "Int" {
            return None;
        }
        param_sorts.push(psort);
    }
    if param_sorts.is_empty() {
        Some(format!("(declare-const {} {})", fname, ret_sort))
    } else {
        Some(format!(
            "(declare-fun {} ({}) {})",
            fname,
            param_sorts.join(" "),
            ret_sort
        ))
    }
}

fn collect_define_funs<'c, 's>(
    cmds: &'c [SExpr],
    src: &'s str,
    abstracted_fns: &BTreeSet<&str>,
) -> BTreeMap<&'s str, DefineFunInfo<'c, 's>> {
    let mut out = BTreeMap::new();
    for cmd in cmds {
        let Some(items) = cmd.as_list() else {
            continue;
        };
        if items.len() == 5
            && items[0].as_atom(src) == Some("define-fun")
            && let Some(fname) = items[1].as_atom(src)
            && !abstracted_fns.contains(fname)
            && let Some(param_list) = items[2].as_list()
        {
            let body = &items[4];
            let mut params = Vec::with_capacity(param_list.len());
            let mut ok = true;
            for p in param_list {
                if let Some(pair) = p.as_list()
                    && pair.len() == 2
                    && let Some(pn) = pair[0].as_atom(src)
                {
                    params.push(pn);
                } else {
                    ok = false;
                    break;
                }
            }
            if ok && !params.is_empty() {
                out.insert(fname, DefineFunInfo { params, body });
            }
        }
    }
    out
}

struct LetFrame {
    /// Complete SMT-LIB2 binding list string, e.g. `((x 1) (y (+ a b)))`.
    bindings_smt: String,
    /// Bound variable names -> RHS text (for single-frame atom simplification).
    entries: Vec<(String, String)>,
}

fn expr_mentions_any_frame_var(expr: &SExpr, src: &str, frames: &[LetFrame]) -> bool {
    if frames.is_empty() {
        return false;
    }
    match expr {
        SExpr::Atom(r) => {
            let name = &src[r.clone()];
            frames
                .iter()
                .any(|f| f.entries.iter().any(|(k, _)| k == name))
        }
        SExpr::List(_, items) => items
            .iter()
            .any(|it| expr_mentions_any_frame_var(it, src, frames)),
    }
}

/// Closes `expr` against enclosing lexical `frames` so the resulting SMT-LIB2 term is 100% valid
/// and capture-free at global scope. Returns `None` if the closed term exceeds `MAX_ARG_TERM_BYTES`.
fn close_expr_in_global_scope(expr: &SExpr, src: &str, frames: &[LetFrame]) -> Option<String> {
    let raw = expr.text(src);
    if !expr_mentions_any_frame_var(expr, src, frames) {
        return (raw.len() <= MAX_ARG_TERM_BYTES).then(|| raw.to_string());
    }
    // Single-frame bare atom fast-path: `(let ((x rhs)) x)` == `rhs` directly!
    if frames.len() == 1
        && let Some(atom) = expr.as_atom(src)
        && let Some((_, rhs)) = frames[0].entries.iter().find(|(k, _)| k == atom)
    {
        return (rhs.len() <= MAX_ARG_TERM_BYTES).then(|| rhs.clone());
    }
    let mut out = String::with_capacity(raw.len() + frames.len() * 32);
    for f in frames {
        out.push_str("(let ");
        out.push_str(&f.bindings_smt);
        out.push(' ');
        if out.len() > MAX_ARG_TERM_BYTES {
            return None;
        }
    }
    out.push_str(raw);
    for _ in frames {
        out.push(')');
    }
    (out.len() <= MAX_ARG_TERM_BYTES).then_some(out)
}

struct InstCollector<'c, 's> {
    axioms: &'c [PatternAxiom<'s>],
    axioms_by_fn: BTreeMap<&'s str, Vec<usize>>,
    define_funs: &'c BTreeMap<&'s str, DefineFunInfo<'c, 's>>,
    define_src: &'s str,
    seen: BTreeSet<(usize, Vec<String>)>,
    emitted: Vec<String>,
    added_bytes: usize,
}

impl<'c, 's> InstCollector<'c, 's> {
    fn new(
        axioms: &'c [PatternAxiom<'s>],
        define_funs: &'c BTreeMap<&'s str, DefineFunInfo<'c, 's>>,
        define_src: &'s str,
    ) -> Self {
        let mut axioms_by_fn: BTreeMap<&'s str, Vec<usize>> = BTreeMap::new();
        for (i, ax) in axioms.iter().enumerate() {
            axioms_by_fn.entry(ax.trigger_fn).or_default().push(i);
        }
        Self {
            axioms,
            axioms_by_fn,
            define_funs,
            define_src,
            seen: BTreeSet::new(),
            emitted: Vec::new(),
            added_bytes: 0,
        }
    }

    fn is_full(&self) -> bool {
        self.emitted.len() >= MAX_GROUND_INSTANCES || self.added_bytes >= MAX_GROUND_ADDED_BYTES
    }

    fn walk_expr(&mut self, expr: &SExpr, src: &str, frames: &mut Vec<LetFrame>, def_depth: usize) {
        if self.is_full() {
            return;
        }
        let Some(items) = expr.as_list() else {
            return;
        };
        if items.is_empty() {
            return;
        }
        let Some(head) = items[0].as_atom(src) else {
            for it in items {
                self.walk_expr(it, src, frames, def_depth);
            }
            return;
        };

        if head == "let" && items.len() == 3 {
            let Some(blist) = items[1].as_list() else {
                return;
            };
            let mut entries = Vec::with_capacity(blist.len());
            for b in blist {
                let Some(pair) = b.as_list() else {
                    return;
                };
                if pair.len() != 2 {
                    return;
                }
                let Some(bname) = pair[0].as_atom(src) else {
                    return;
                };
                // Parallel SMT-LIB2 `let`: evaluate RHS expressions in outer `frames` first.
                self.walk_expr(&pair[1], src, frames, def_depth);
                entries.push((bname.to_string(), pair[1].text(src).to_string()));
            }
            frames.push(LetFrame {
                bindings_smt: items[1].text(src).to_string(),
                entries,
            });
            self.walk_expr(&items[2], src, frames, def_depth);
            frames.pop();
            return;
        }

        // Recurse into arguments first so nested trigger calls `(f (g x))` are harvested.
        for arg in &items[1..] {
            self.walk_expr(arg, src, frames, def_depth);
            if self.is_full() {
                return;
            }
        }

        // Direct trigger match `(f a_0 ... a_{k-1})`.
        if let Some(ax_indices) = self.axioms_by_fn.get(head).cloned() {
            let actuals = &items[1..];
            for ax_idx in ax_indices {
                if self.is_full() {
                    return;
                }
                let ax = &self.axioms[ax_idx];
                if actuals.len() != ax.params.len() {
                    continue;
                }
                let mut bound_vals: Vec<Option<String>> = vec![None; ax.params.len()];
                let mut all_ok = true;
                for (arg_pos, arg_expr) in actuals.iter().enumerate() {
                    let Some(closed) = close_expr_in_global_scope(arg_expr, src, frames) else {
                        all_ok = false;
                        break;
                    };
                    let pidx = ax.trigger_arg_to_param[arg_pos];
                    bound_vals[pidx] = Some(closed);
                }
                if !all_ok {
                    continue;
                }
                let vals: Vec<String> = bound_vals.into_iter().map(|v| v.unwrap()).collect();
                if !self.seen.insert((ax_idx, vals.clone())) {
                    continue;
                }
                let mut bind_str = String::new();
                for (i, (pname, val)) in ax.params.iter().zip(vals.iter()).enumerate() {
                    if i > 0 {
                        bind_str.push(' ');
                    }
                    bind_str.push('(');
                    bind_str.push_str(pname);
                    bind_str.push(' ');
                    bind_str.push_str(val);
                    bind_str.push(')');
                }
                let inst = format!("(assert (let ({}) {}))\n", bind_str, ax.body_src);
                if self.added_bytes + inst.len() > MAX_GROUND_ADDED_BYTES {
                    continue;
                }
                self.added_bytes += inst.len();
                self.emitted.push(inst);
            }
        }

        // Bounded trigger discovery inside non-recursive `define-fun` calls that wrap trigger fns.
        if def_depth < MAX_DEF_EXPAND_DEPTH
            && let Some(df) = self.define_funs.get(head)
            && items.len() == df.params.len() + 1
        {
            let mut entries = Vec::with_capacity(df.params.len());
            let mut bind_str = String::from("(");
            let mut all_ok = true;
            for (i, (&pname, arg_expr)) in df.params.iter().zip(items[1..].iter()).enumerate() {
                let Some(closed) = close_expr_in_global_scope(arg_expr, src, frames) else {
                    all_ok = false;
                    break;
                };
                if i > 0 {
                    bind_str.push(' ');
                }
                bind_str.push('(');
                bind_str.push_str(pname);
                bind_str.push(' ');
                bind_str.push_str(&closed);
                bind_str.push(')');
                entries.push((pname.to_string(), closed));
            }
            bind_str.push(')');
            if all_ok {
                // `closed` args are already closed at global scope, so `df.body` walks under a
                // fresh lexical frame with zero capture of caller's local `let` variables.
                let mut def_frames = vec![LetFrame {
                    bindings_smt: bind_str,
                    entries,
                }];
                self.walk_expr(df.body, self.define_src, &mut def_frames, def_depth + 1);
            }
        }
    }
}

/// Returns `true` iff every quantifier in `preamble` is a top-level `:pattern`-guarded
/// `(assert (forall ...))` axiom whose trigger matches a `(declare-fun ...)` in `preamble`,
/// zero `exists` appear anywhere, AND any `int2bv`/`bv2nat`/`bv2int` occurrences appear ONLY
/// inside abstractable `(define-fun ...)` helpers over `Int -> Int|Bool`.
pub(super) fn preamble_supports_sound_weakening(preamble: &str) -> bool {
    let Some(cmds) = Parser::new(preamble).parse_all() else {
        return false;
    };
    let declared_funs = collect_declared_funs(&cmds, preamble);
    for cmd in &cmds {
        let txt = cmd.text(preamble);
        if contains_quantifier_atom(cmd, preamble) {
            if has_bv_int_conv(txt)
                || try_parse_pattern_axiom(cmd, preamble, &declared_funs).is_none()
            {
                return false;
            }
        } else if has_bv_int_conv(txt) && try_abstract_bv_conv_define_fun(cmd, preamble).is_none() {
            return false;
        }
    }
    true
}

/// Prepares a pre-checked single-`check-sat` SMT-LIB2 `script` (already verified to contain zero
/// unsupported non-quantifier/non-bvconv theories and zero `exists`) for `taut-lean`:
/// - Returns `Some(PreparedTautLeanScript::Exact(script))` if `script` is quantifier-free and
///   free of `int2bv`/`bv2nat`/`bv2int`.
/// - Returns `Some(PreparedTautLeanScript::WeakenedUnsatOnly(ground))` when sound weakening
///   applies: replacing top-level `:pattern`-guarded `(assert (forall ...))` axioms with bounded,
///   capture-free ground instances and/or abstracting `int2bv`/`bv2nat`/`bv2int` `define-fun`
///   helpers over `Int -> Int|Bool` into uninterpreted `(declare-fun ...)` declarations.
/// - Returns `None` (fail closed) on any un-patterned, negated, nested, or malformed quantifier,
///   or any `int2bv`/`bv2nat`/`bv2int` outside an abstractable `define-fun`.
pub(super) fn prepare_script_for_taut_lean<'a>(
    script: &'a str,
) -> Option<PreparedTautLeanScript<'a>> {
    if !script.contains("(forall") && !has_bv_int_conv(script) {
        return Some(PreparedTautLeanScript::Exact(script));
    }
    let cmds = Parser::new(script).parse_all()?;
    let declared_funs = collect_declared_funs(&cmds, script);

    enum EmittedCmd<'a> {
        Verbatim(&'a SExpr),
        Replaced(String),
    }

    let mut axioms: Vec<PatternAxiom<'a>> = Vec::new();
    let mut emitted_cmds: Vec<EmittedCmd<'_>> = Vec::with_capacity(cmds.len());
    let mut abstracted_fns: BTreeSet<&'a str> = BTreeSet::new();
    let mut weakened = false;

    for cmd in &cmds {
        let txt = cmd.text(script);
        if contains_quantifier_atom(cmd, script) {
            if has_bv_int_conv(txt) {
                return None;
            }
            let ax = try_parse_pattern_axiom(cmd, script, &declared_funs)?;
            axioms.push(ax);
            weakened = true;
        } else if has_bv_int_conv(txt) {
            let abs_decl = try_abstract_bv_conv_define_fun(cmd, script)?;
            if let Some(items) = cmd.as_list()
                && let Some(fname) = items.get(1).and_then(|e| e.as_atom(script))
            {
                abstracted_fns.insert(fname);
            }
            emitted_cmds.push(EmittedCmd::Replaced(abs_decl));
            weakened = true;
        } else {
            emitted_cmds.push(EmittedCmd::Verbatim(cmd));
        }
    }
    if !weakened {
        return Some(PreparedTautLeanScript::Exact(script));
    }

    let mut added_insts: Vec<String> = Vec::new();
    let mut added_bytes = 0usize;
    if !axioms.is_empty() {
        let define_funs = collect_define_funs(&cmds, script, &abstracted_fns);
        let mut collector = InstCollector::new(&axioms, &define_funs, script);

        // Round 1: harvest ground trigger applications from all quantifier-free `(assert ...)` cmds.
        let mut frames = Vec::new();
        for ec in &emitted_cmds {
            if let EmittedCmd::Verbatim(cmd) = ec
                && let Some(items) = cmd.as_list()
                && items.len() == 2
                && items[0].as_atom(script) == Some("assert")
            {
                collector.walk_expr(&items[1], script, &mut frames, 0);
            }
        }

        // Round 2: harvest secondary trigger calls generated by Round-1 bodies (e.g. `f` ensures `g(x)`).
        let round1_count = collector.emitted.len();
        if round1_count > 0 && !collector.is_full() {
            let round1_src: String = collector.emitted.concat();
            if let Some(r1_cmds) = Parser::new(&round1_src).parse_all() {
                let mut r2_frames = Vec::new();
                for cmd in &r1_cmds {
                    if let Some(items) = cmd.as_list()
                        && items.len() == 2
                        && items[0].as_atom(&round1_src) == Some("assert")
                    {
                        collector.walk_expr(&items[1], &round1_src, &mut r2_frames, 0);
                    }
                }
            }
        }
        added_bytes = collector.added_bytes;
        added_insts = collector.emitted;
    }

    let mut out = String::with_capacity(script.len() + added_bytes);
    let mut inserted_instances = false;
    for ec in &emitted_cmds {
        match ec {
            EmittedCmd::Verbatim(cmd) => {
                let is_check_sat = cmd
                    .as_list()
                    .is_some_and(|it| it.len() == 1 && it[0].as_atom(script) == Some("check-sat"));
                if is_check_sat && !inserted_instances {
                    for inst in &added_insts {
                        out.push_str(inst);
                    }
                    inserted_instances = true;
                }
                out.push_str(cmd.text(script));
                out.push('\n');
            }
            EmittedCmd::Replaced(decl) => {
                out.push_str(decl);
                out.push('\n');
            }
        }
    }
    if !inserted_instances {
        return None;
    }
    Some(PreparedTautLeanScript::WeakenedUnsatOnly(out))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ground_instantiates_pattern_forall_and_keeps_quantifier_free_exact() {
        let qf = "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (>= x 0))\n(check-sat)\n";
        assert_eq!(
            prepare_script_for_taut_lean(qf),
            Some(PreparedTautLeanScript::Exact(qf))
        );

        let pat = "(set-logic ALL)\n\
            (declare-fun clamp (Int) Int)\n\
            (declare-const a Int)\n\
            (assert (forall ((n Int)) (! (>= (clamp n) 0) :pattern ((clamp n)))))\n\
            (assert (not (>= (clamp (+ a 1)) 0)))\n\
            (check-sat)\n";
        let Some(PreparedTautLeanScript::WeakenedUnsatOnly(ground)) =
            prepare_script_for_taut_lean(pat)
        else {
            panic!("expected WeakenedUnsatOnly ground script");
        };
        assert!(!ground.contains("forall"));
        assert!(ground.contains("(assert (let ((n (+ a 1))) (>= (clamp n) 0)))"));
    }

    #[test]
    fn ground_instantiator_rejects_unpatterned_negated_nested_and_mismatched_foralls() {
        // Un-patterned forall -> fail closed (`None`)
        let no_pat = "(set-logic ALL)\n\
            (declare-fun f (Int) Int)\n\
            (assert (forall ((n Int)) (>= (f n) 0)))\n\
            (check-sat)\n";
        assert_eq!(prepare_script_for_taut_lean(no_pat), None);
        assert!(!preamble_supports_sound_weakening(no_pat));

        // Negated forall -> fail closed (`None`)
        let negated = "(set-logic ALL)\n\
            (declare-fun f (Int) Int)\n\
            (assert (not (forall ((n Int)) (! (>= (f n) 0) :pattern ((f n))))))\n\
            (check-sat)\n";
        assert_eq!(prepare_script_for_taut_lean(negated), None);

        // Nested forall inside body -> fail closed (`None`)
        let nested = "(set-logic ALL)\n\
            (declare-fun f (Int) Int)\n\
            (assert (forall ((n Int)) (! (forall ((m Int)) (>= (f n) m)) :pattern ((f n)))))\n\
            (check-sat)\n";
        assert_eq!(prepare_script_for_taut_lean(nested), None);

        // Sort mismatch between forall binder and declare-fun -> fail closed (`None`)
        let sort_mismatch = "(set-logic ALL)\n\
            (declare-fun f (Bool) Int)\n\
            (assert (forall ((n Int)) (! (>= (f n) 0) :pattern ((f n)))))\n\
            (check-sat)\n";
        assert_eq!(prepare_script_for_taut_lean(sort_mismatch), None);
    }

    #[test]
    fn ground_instantiator_handles_let_capture_and_define_fun_wrappers() {
        let with_let_and_def = "(set-logic ALL)\n\
            (declare-fun helper (Int) Int)\n\
            (define-fun wrap ((x Int)) Int (+ (helper x) 1))\n\
            (declare-const a Int)\n\
            (assert (forall ((n Int)) (! (>= (helper n) 0) :pattern ((helper n)))))\n\
            (assert (let ((z (+ a 2))) (not (>= (wrap z) 1))))\n\
            (check-sat)\n";
        let Some(PreparedTautLeanScript::WeakenedUnsatOnly(ground)) =
            prepare_script_for_taut_lean(with_let_and_def)
        else {
            panic!("expected WeakenedUnsatOnly ground script");
        };
        assert!(!ground.contains("forall"));
        // Single-frame bare atom `z` simplifies cleanly to `(+ a 2)` with zero free local vars.
        assert!(ground.contains("(assert (let ((n (+ a 2))) (>= (helper n) 0)))"));

        // Nested 2-frame `let` closes arguments against both enclosing frames without capture.
        let nested_let = "(set-logic ALL)\n\
            (declare-fun helper (Int) Int)\n\
            (declare-const a Int)\n\
            (assert (forall ((n Int)) (! (>= (helper n) 0) :pattern ((helper n)))))\n\
            (assert (let ((u (+ a 1))) (let ((z (+ u 2))) (not (>= (helper (+ z 1)) 0)))))\n\
            (check-sat)\n";
        let Some(PreparedTautLeanScript::WeakenedUnsatOnly(ground_nested)) =
            prepare_script_for_taut_lean(nested_let)
        else {
            panic!("expected WeakenedUnsatOnly ground script for nested let");
        };
        assert!(!ground_nested.contains("forall"));
        assert!(ground_nested.contains(
            "(assert (let ((n (let ((u (+ a 1))) (let ((z (+ u 2))) (+ z 1))))) (>= (helper n) 0)))"
        ));
    }

    #[test]
    fn ground_instantiator_runs_second_round_for_chained_summaries() {
        let chained = "(set-logic ALL)\n\
            (declare-fun f (Int) Int)\n\
            (declare-fun g (Int) Int)\n\
            (declare-const x Int)\n\
            (assert (forall ((n Int)) (! (= (f n) (g n)) :pattern ((f n)))))\n\
            (assert (forall ((m Int)) (! (>= (g m) 0) :pattern ((g m)))))\n\
            (assert (not (>= (f x) 0)))\n\
            (check-sat)\n";
        let Some(PreparedTautLeanScript::WeakenedUnsatOnly(ground)) =
            prepare_script_for_taut_lean(chained)
        else {
            panic!("expected WeakenedUnsatOnly ground script");
        };
        assert!(ground.contains("(assert (let ((n x)) (= (f n) (g n))))"));
        assert!(ground.contains("(assert (let ((m x)) (>= (g m) 0)))"));
    }

    #[test]
    fn abstracts_int2bv_define_fun_helpers_soundly_and_rejects_direct_assert_int2bv() {
        let def_only = "(set-logic ALL)\n\
            (define-fun bit_set ((w Int) (b Int)) Bool (not (= (bv2nat (bvand ((_ int2bv 64) w) (bvshl ((_ int2bv 64) 1) ((_ int2bv 64) b)))) 0)))\n\
            (define-fun can_free ((n Int) (w Int) (b Int)) Bool (ite (< n 1) false (bit_set w b)))\n\
            (declare-const n Int)\n\
            (declare-const w Int)\n\
            (declare-const b Int)\n\
            (assert (can_free n w b))\n\
            (assert (not (>= n 1)))\n\
            (check-sat)\n";
        let Some(PreparedTautLeanScript::WeakenedUnsatOnly(abs)) =
            prepare_script_for_taut_lean(def_only)
        else {
            panic!("expected WeakenedUnsatOnly for int2bv define-fun helper");
        };
        assert!(!abs.contains("int2bv"));
        assert!(abs.contains("(declare-fun bit_set (Int Int) Bool)"));
        assert!(abs.contains("(define-fun can_free "));

        // Direct `int2bv` inside `(assert ...)` MUST fail closed (`None`)!
        let direct = "(set-logic ALL)\n\
            (declare-const x Int)\n\
            (assert (= (bv2int ((_ int2bv 64) x)) 0))\n\
            (check-sat)\n";
        assert_eq!(prepare_script_for_taut_lean(direct), None);
        assert!(!preamble_supports_sound_weakening(direct));
    }
}
