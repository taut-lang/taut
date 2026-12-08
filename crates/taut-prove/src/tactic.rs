//! LCF-Style Interactive Proof Tactic Engine (Layer-3 Complete Formal Verification).
//!
//! Strictly follows the Milner/LCF soundness discipline:
//! - Tactics manipulate an open stack of `Goal`s and compose a proof-term validation closure.
//! - Untrusted tactics can NEVER forge a theorem: every completed proof produces a concrete
//!   De Bruijn `dep_kernel::Term` that is independently verified by `dep_kernel::KernelEnv::check_type`
//!   with **ZERO Z3 dependency**.
//! - Every tactic step records exact `GoalDisplay` before/after snapshots (indexed by source `Span`)
//!   to power the LSP Live Goal Panel (`taut/proofGoals` & hover).

use crate::dep_kernel::{CtorDecl, DefDecl, EnvEntry, InductiveDecl, KernelEnv, Level, LocalCtx, Term};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use taut_syntax::*;

// =================================================================================================
// 1. Public Goal / Trace / Result Types (Shared with `taut-verify` and LSP)
// =================================================================================================

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GoalHypDisplay {
    pub name: String,
    pub ty: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GoalDisplay {
    pub id: usize,
    pub hyps: Vec<GoalHypDisplay>,
    pub target: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TacticTraceStep {
    pub step_index: usize,
    pub tactic: String,
    pub span: Span,
    pub goals_before: Vec<GoalDisplay>,
    pub goals_after: Vec<GoalDisplay>,
    pub error: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofScriptResult {
    pub ok: bool,
    pub theorem_name: String,
    pub goal_type_pretty: String,
    pub proof_term: Option<Term>,
    pub initial_goals: Vec<GoalDisplay>,
    pub remaining_goals: Vec<GoalDisplay>,
    pub trace: Vec<TacticTraceStep>,
    pub error: Option<String>,
}

// =================================================================================================
// 2. Pretty Printer for De Bruijn Terms (LSP Goal Panel & Diagnostics)
// =================================================================================================

pub fn pretty_term(term: &Term, names: &BTreeMap<u64, String>, bvars: &[String]) -> String {
    match term {
        Term::Sort(l) => {
            let nl = l.normalize();
            if nl.is_zero() {
                "Prop".into()
            } else if nl.as_nat() == Some(1) {
                "Type".into()
            } else if let Level::Succ(inner) = nl {
                match *inner {
                    Level::Param(u) => format!("Type {}", u),
                    other => {
                        if let Some(k) = other.as_nat() {
                            format!("Type {}", k)
                        } else {
                            format!("Type {:?}", other)
                        }
                    }
                }
            } else {
                format!("Sort {:?}", nl)
            }
        }
        Term::BVar(i) => {
            let idx = *i as usize;
            if idx < bvars.len() {
                bvars[bvars.len() - 1 - idx].clone()
            } else {
                format!("#{}", i)
            }
        }
        Term::FVar(id) => names
            .get(id)
            .cloned()
            .unwrap_or_else(|| format!("_fv{}", id)),
        Term::Const(n, _) => n.clone(),
        Term::App(_, _) => {
            let (head, args) = term.split_app();
            if let Term::Const(cname, _) = head {
                if cname == "Eq" && args.len() == 3 {
                    return format!(
                        "{} = {}",
                        pretty_term(args[1], names, bvars),
                        pretty_term(args[2], names, bvars)
                    );
                }
                if cname == "And" && args.len() == 2 {
                    return format!(
                        "({} ∧ {})",
                        pretty_term(args[0], names, bvars),
                        pretty_term(args[1], names, bvars)
                    );
                }
                if cname == "Or" && args.len() == 2 {
                    return format!(
                        "({} ∨ {})",
                        pretty_term(args[0], names, bvars),
                        pretty_term(args[1], names, bvars)
                    );
                }
            }
            let h = pretty_term(head, names, bvars);
            let ps: Vec<String> = args
                .into_iter()
                .map(|a| {
                    let s = pretty_term(a, names, bvars);
                    if s.contains(' ') && !s.starts_with('(') {
                        format!("({})", s)
                    } else {
                        s
                    }
                })
                .collect();
            format!("{} {}", h, ps.join(" "))
        }
        Term::Pi(n, dom, cod) => {
            let d = pretty_term(dom, names, bvars);
            if !cod.has_loose_bvar(0) && n == "_" {
                let mut nb = bvars.to_vec();
                nb.push("_".into());
                let c = pretty_term(cod, names, &nb);
                format!("{} → {}", d, c)
            } else {
                let mut nb = bvars.to_vec();
                nb.push(n.clone());
                let c = pretty_term(cod, names, &nb);
                format!("∀ ({} : {}), {}", n, d, c)
            }
        }
        Term::Lam(n, dom, body) => {
            let d = pretty_term(dom, names, bvars);
            let mut nb = bvars.to_vec();
            nb.push(n.clone());
            let b = pretty_term(body, names, &nb);
            format!("λ ({} : {}), {}", n, d, b)
        }
        Term::Let(n, ty, val, body) => {
            let t = pretty_term(ty, names, bvars);
            let v = pretty_term(val, names, bvars);
            let mut nb = bvars.to_vec();
            nb.push(n.clone());
            let b = pretty_term(body, names, &nb);
            format!("let {} : {} := {} in {}", n, t, v, b)
        }
        Term::Fix { name, .. } => format!("fix {}", name),
    }
}

// =================================================================================================
// 3. LCF Goal Stack & Validation Tree
// =================================================================================================

#[derive(Debug, Clone)]
pub struct Goal {
    pub id: usize,
    pub ctx: LocalCtx,
    pub hyps: Vec<(String, u64, Term)>,
    pub target: Term,
}

impl Goal {
    pub fn display(&self) -> GoalDisplay {
        let mut names = BTreeMap::new();
        let mut hyps_disp = Vec::with_capacity(self.hyps.len());
        for (n, fv, ty) in &self.hyps {
            let ty_s = pretty_term(ty, &names, &[]);
            names.insert(*fv, n.clone());
            hyps_disp.push(GoalHypDisplay {
                name: n.clone(),
                ty: ty_s,
            });
        }
        let target = pretty_term(&self.target, &names, &[]);
        GoalDisplay {
            id: self.id,
            hyps: hyps_disp,
            target,
        }
    }

    pub fn lookup_hyp(&self, name: &str) -> Option<(u64, &Term)> {
        self.hyps
            .iter()
            .rev()
            .find(|(n, _, _)| n == name)
            .map(|(_, fv, ty)| (*fv, ty))
    }

    fn fresh_name(&self, base: &str) -> String {
        if !self.hyps.iter().any(|(n, _, _)| n == base) {
            return base.to_string();
        }
        for k in 1..1000 {
            let cand = format!("{}{}", base, k);
            if !self.hyps.iter().any(|(n, _, _)| n == &cand) {
                return cand;
            }
        }
        format!("{}_fresh", base)
    }
}

/// Tree of LCF proof-term combinators mirroring open subgoals (1-to-1 with `goals`).
enum ProofBuilder {
    Hole(usize),
    Complete(Term),
    Lam {
        name: String,
        dom: Term,
        fv: u64,
        body: Box<ProofBuilder>,
    },
    App {
        func: Box<ProofBuilder>,
        arg: Box<ProofBuilder>,
    },
    Let {
        name: String,
        ty: Term,
        fv: u64,
        val: Box<ProofBuilder>,
        body: Box<ProofBuilder>,
    },
}

impl ProofBuilder {
    fn fill_hole_opt(&mut self, hole_id: usize, replacement: &mut Option<ProofBuilder>) -> bool {
        match self {
            ProofBuilder::Hole(id) if *id == hole_id => {
                if let Some(r) = replacement.take() {
                    *self = r;
                    return true;
                }
                false
            }
            ProofBuilder::Hole(_) | ProofBuilder::Complete(_) => false,
            ProofBuilder::Lam { body, .. } => body.fill_hole_opt(hole_id, replacement),
            ProofBuilder::App { func, arg } => {
                func.fill_hole_opt(hole_id, replacement) || arg.fill_hole_opt(hole_id, replacement)
            }
            ProofBuilder::Let { val, body, .. } => {
                val.fill_hole_opt(hole_id, replacement) || body.fill_hole_opt(hole_id, replacement)
            }
        }
    }

    fn build(self) -> Result<Term, String> {
        match self {
            ProofBuilder::Hole(id) => Err(format!("unsolved proof goal #{}", id)),
            ProofBuilder::Complete(t) => Ok(t),
            ProofBuilder::Lam { name, dom, fv, body } => {
                let b = body.build()?;
                Ok(Term::Lam(name, Box::new(dom), Box::new(b.abstract_fvar(fv, 0))))
            }
            ProofBuilder::App { func, arg } => {
                Ok(Term::App(Box::new(func.build()?), Box::new(arg.build()?)))
            }
            ProofBuilder::Let {
                name,
                ty,
                fv,
                val,
                body,
            } => {
                let v = val.build()?;
                let b = body.build()?;
                Ok(Term::Let(
                    name,
                    Box::new(ty),
                    Box::new(v),
                    Box::new(b.abstract_fvar(fv, 0)),
                ))
            }
        }
    }

    fn apps(mut f: ProofBuilder, args: Vec<ProofBuilder>) -> ProofBuilder {
        for a in args {
            f = ProofBuilder::App {
                func: Box::new(f),
                arg: Box::new(a),
            };
        }
        f
    }
}

/// Interactive LCF Tactic Engine state.
pub struct TacticEngine<'a> {
    pub env: &'a KernelEnv,
    pub goals: Vec<Goal>,
    next_goal_id: usize,
    builder: ProofBuilder,
}

impl<'a> TacticEngine<'a> {
    pub fn new(env: &'a KernelEnv, target: Term) -> Self {
        let g = Goal {
            id: 0,
            ctx: LocalCtx::default(),
            hyps: Vec::new(),
            target,
        };
        Self {
            env,
            goals: vec![g],
            next_goal_id: 1,
            builder: ProofBuilder::Hole(0),
        }
    }

    pub fn new_with_ctx(env: &'a KernelEnv, ctx: LocalCtx, hyps: Vec<(String, u64, Term)>, target: Term) -> Self {
        let g = Goal {
            id: 0,
            ctx,
            hyps,
            target,
        };
        Self {
            env,
            goals: vec![g],
            next_goal_id: 1,
            builder: ProofBuilder::Hole(0),
        }
    }

    fn alloc_goal_id(&mut self) -> usize {
        let id = self.next_goal_id;
        self.next_goal_id += 1;
        id
    }

    pub fn display_goals(&self) -> Vec<GoalDisplay> {
        self.goals.iter().map(|g| g.display()).collect()
    }

    fn replace_goal(&mut self, goal_id: usize, replacement: ProofBuilder, new_subgoals: Vec<Goal>) {
        let mut opt = Some(replacement);
        let filled = self.builder.fill_hole_opt(goal_id, &mut opt);
        debug_assert!(filled, "goal_id {} missing from ProofBuilder", goal_id);
        let rest = self.goals.split_off(1);
        self.goals = new_subgoals;
        self.goals.extend(rest);
    }

    /// Parses a simple tactic term expression in the context of `goal` (supports identifiers,
    /// qualified constants like `Nat.zero` / `Eq.refl`, numeric literals `0`/`1`/`2`, and parenthesized applications).
    fn parse_term_in_goal(&self, goal: &Goal, raw: &str) -> Result<Term, String> {
        let tokens = tokenize_tactic_term(raw);
        if tokens.is_empty() {
            return Err("empty term in tactic".into());
        }
        let mut pos = 0usize;
        let term = self.parse_tactic_app(goal, &tokens, &mut pos)?;
        if pos < tokens.len() {
            return Err(format!("unexpected trailing token `{}` in tactic term", tokens[pos]));
        }
        Ok(term)
    }

    fn parse_tactic_app(&self, goal: &Goal, toks: &[String], pos: &mut usize) -> Result<Term, String> {
        let mut acc = self.parse_tactic_atom(goal, toks, pos)?;
        while *pos < toks.len() && toks[*pos] != ")" && toks[*pos] != "," {
            let arg = self.parse_tactic_atom(goal, toks, pos)?;
            acc = Term::app(acc, arg);
        }
        Ok(acc)
    }

    fn parse_tactic_atom(&self, goal: &Goal, toks: &[String], pos: &mut usize) -> Result<Term, String> {
        if *pos >= toks.len() {
            return Err("unexpected end of tactic term".into());
        }
        let tok = &toks[*pos];
        if tok == "(" {
            *pos += 1;
            let inner = self.parse_tactic_app(goal, toks, pos)?;
            if *pos >= toks.len() || toks[*pos] != ")" {
                return Err("unclosed `(` in tactic term".into());
            }
            *pos += 1;
            return Ok(inner);
        }
        *pos += 1;
        if let Ok(n) = tok.parse::<u32>() {
            if n > 64 {
                return Err(format!(
                    "Nat literal `{}` exceeds De Bruijn Peano encoding limit (64) — fail-closed",
                    n
                ));
            }
            let mut t = Term::c("Nat.zero");
            for _ in 0..n {
                t = Term::app(Term::c("Nat.succ"), t);
            }
            return Ok(t);
        }
        if tok == "succ" {
            return Ok(Term::c("Nat.succ"));
        }
        if tok == "Prop" {
            return Ok(Term::prop());
        }
        if tok == "Type" || tok == "Type0" {
            return Ok(Term::type0());
        }
        if tok == "Type1" {
            return Ok(Term::Sort(Level::from_nat(2)));
        }
        if tok == "Type2" {
            return Ok(Term::Sort(Level::from_nat(3)));
        }
        if let Some((fv, _)) = goal.lookup_hyp(tok) {
            return Ok(Term::FVar(fv));
        }
        if let Some(entry) = self.env.entries.get(tok) {
            let lcount = match entry {
                EnvEntry::Def { level_params, .. }
                | EnvEntry::Inductive { level_params, .. }
                | EnvEntry::Ctor { level_params, .. } => level_params.len(),
                EnvEntry::Recursor(r) => r.level_params.len(),
            };
            // Default universe levels to `Zero` (works for `Eq.{0}`, `Eq.refl.{0}`, etc.)
            return Ok(Term::Const(tok.clone(), vec![Level::zero(); lcount]));
        }
        Err(format!("unknown identifier `{}` in tactic term", tok))
    }

    /// Executes a single tactic command (`tactic` + `args`) on the active (top) goal.
    pub fn apply_step(&mut self, tactic: &str, args: &[String]) -> Result<(), String> {
        if self.goals.is_empty() {
            return Err(format!("no open goals remaining before tactic `{}`", tactic));
        }
        match tactic {
            "intro" => self.tac_intro(args.first().map(|s| s.as_str())),
            "intros" => {
                if args.is_empty() {
                    let mut introduced = 0usize;
                    while self.tac_intro(None).is_ok() {
                        introduced += 1;
                        if introduced > 64 {
                            break;
                        }
                    }
                    if introduced == 0 {
                        Err("`intros` found no ∀ / → binder to introduce".into())
                    } else {
                        Ok(())
                    }
                } else {
                    for a in args {
                        self.tac_intro(Some(a.as_str()))?;
                    }
                    Ok(())
                }
            }
            "assumption" => self.tac_assumption(),
            "exact" => {
                let expr_str = args.join(" ");
                self.tac_exact(&expr_str)
            }
            "refl" | "rfl" => self.tac_refl(),
            "sym" | "symmetry" => self.tac_sym(),
            "trivial" => self.tac_trivial(),
            "split" | "constructor" => self.tac_split(),
            "left" => self.tac_or_side(true),
            "right" => self.tac_or_side(false),
            "exfalso" => self.tac_exfalso(),
            "apply" => {
                let expr_str = args.join(" ");
                self.tac_apply(&expr_str)
            }
            "cases" => {
                let h = args
                    .first()
                    .ok_or_else(|| "`cases` requires a hypothesis name".to_string())?;
                self.tac_cases(h)
            }
            "induction" => {
                let v = args
                    .first()
                    .ok_or_else(|| "`induction` requires a variable name".to_string())?;
                self.tac_induction(v)
            }
            "rewrite" | "rw" => self.tac_rewrite(args),
            "simp" => self.tac_simp(args),
            "have" => self.tac_have(args),
            "exists" | "use" => {
                let w = args.join(" ");
                self.tac_exists(&w)
            }
            "calc" => self.tac_calc(args),
            "omega" => self.tac_omega(),
            "ring" => self.tac_ring(),
            "smt_cert" => self.tac_smt_cert(),
            other => Err(format!("unknown proof tactic `{}`", other)),
        }
    }

    fn tac_intro(&mut self, name_opt: Option<&str>) -> Result<(), String> {
        let g = self.goals[0].clone();
        let w = self.env.whnf(&g.ctx, &g.target).map_err(|e| e.0)?;
        let Term::Pi(p_name, dom, cod) = w else {
            return Err(format!(
                "`intro` expected a ∀ / → goal, found `{}`",
                g.display().target
            ));
        };
        let chosen_name = match name_opt {
            Some(nm) if !nm.is_empty() => nm.to_string(),
            _ => {
                let base = if p_name == "_" { "h" } else { p_name.as_str() };
                g.fresh_name(base)
            }
        };
        let mut ctx2 = g.ctx.clone();
        let fv = ctx2.push(chosen_name.clone(), (*dom).clone(), None);
        let mut hyps2 = g.hyps.clone();
        hyps2.push((chosen_name.clone(), fv, (*dom).clone()));
        let target2 = cod.instantiate(&Term::FVar(fv));
        let sub_id = self.alloc_goal_id();
        let sub_goal = Goal {
            id: sub_id,
            ctx: ctx2,
            hyps: hyps2,
            target: target2,
        };
        self.replace_goal(
            g.id,
            ProofBuilder::Lam {
                name: chosen_name,
                dom: *dom,
                fv,
                body: Box::new(ProofBuilder::Hole(sub_id)),
            },
            vec![sub_goal],
        );
        Ok(())
    }

    fn tac_assumption(&mut self) -> Result<(), String> {
        let g = self.goals[0].clone();
        for (_, fv, hty) in g.hyps.iter().rev() {
            if self
                .env
                .is_def_eq(&g.ctx, hty, &g.target)
                .unwrap_or(false)
            {
                self.replace_goal(g.id, ProofBuilder::Complete(Term::FVar(*fv)), vec![]);
                return Ok(());
            }
        }
        Err(format!(
            "`assumption` found no hypothesis matching `{}`",
            g.display().target
        ))
    }

    fn tac_exact(&mut self, expr_str: &str) -> Result<(), String> {
        let g = self.goals[0].clone();
        let term = self.parse_term_in_goal(&g, expr_str)?;
        self.env
            .check_type(&g.ctx, &term, &g.target)
            .map_err(|e| format!("`exact {}` failed: {}", expr_str, e.0))?;
        self.replace_goal(g.id, ProofBuilder::Complete(term), vec![]);
        Ok(())
    }

    fn tac_refl(&mut self) -> Result<(), String> {
        let g = self.goals[0].clone();
        let w = self.env.whnf(&g.ctx, &g.target).map_err(|e| e.0)?;
        let (head, args) = w.split_app();
        let Term::Const(cname, levels) = head else {
            return Err(format!("`refl` expected an equality goal, found `{}`", g.display().target));
        };
        if cname != "Eq" || args.len() != 3 {
            return Err(format!("`refl` expected `Eq A a b`, found `{}`", g.display().target));
        }
        let a_ty = args[0].clone();
        let lhs = args[1].clone();
        let rhs = args[2].clone();
        if !self.env.is_def_eq(&g.ctx, &lhs, &rhs).map_err(|e| e.0)? {
            return Err(format!(
                "`refl` failed: sides are not definitionally equal (`{}`)",
                g.display().target
            ));
        }
        let proof = Term::apps(Term::Const("Eq.refl".into(), levels.clone()), [a_ty, lhs]);
        self.env.check_type(&g.ctx, &proof, &g.target).map_err(|e| e.0)?;
        self.replace_goal(g.id, ProofBuilder::Complete(proof), vec![]);
        Ok(())
    }

    fn tac_sym(&mut self) -> Result<(), String> {
        let g = self.goals[0].clone();
        let w = self.env.whnf(&g.ctx, &g.target).map_err(|e| e.0)?;
        let (head, args) = w.split_app();
        let Term::Const(cname, levels) = head else {
            return Err("`sym` expected an equality goal `Eq A a b`".into());
        };
        if cname != "Eq" || args.len() != 3 {
            return Err("`sym` expected an equality goal `Eq A a b`".into());
        }
        let u = levels.first().cloned().unwrap_or(Level::zero());
        let a_ty = args[0].clone();
        let lhs = args[1].clone();
        let rhs = args[2].clone();
        let eq_c = Term::Const("Eq".into(), vec![u.clone()]);
        let refl_c = Term::Const("Eq.refl".into(), vec![u.clone()]);
        let rec_c = Term::Const("Eq.rec".into(), vec![Level::zero(), u]);

        // Motive: `λ x : A. λ _ : Eq A rhs x. Eq A x rhs`
        let motive = Term::lam(
            "x",
            a_ty.clone(),
            Term::lam(
                "_",
                Term::apps(eq_c.clone(), [a_ty.lift(1, 0), rhs.lift(1, 0), Term::bvar(0)]),
                Term::apps(eq_c.clone(), [a_ty.lift(2, 0), Term::bvar(1), rhs.lift(2, 0)]),
            ),
        );
        let sub_id = self.alloc_goal_id();
        let sub_target = Term::apps(eq_c, [a_ty.clone(), rhs.clone(), lhs.clone()]);
        let sub_goal = Goal {
            id: sub_id,
            ctx: g.ctx.clone(),
            hyps: g.hyps.clone(),
            target: sub_target,
        };
        let pf = ProofBuilder::apps(
            ProofBuilder::Complete(rec_c),
            vec![
                ProofBuilder::Complete(a_ty.clone()),
                ProofBuilder::Complete(rhs.clone()),
                ProofBuilder::Complete(motive),
                ProofBuilder::Complete(Term::apps(refl_c, [a_ty, rhs])),
                ProofBuilder::Complete(lhs),
                ProofBuilder::Hole(sub_id),
            ],
        );
        self.replace_goal(g.id, pf, vec![sub_goal]);
        Ok(())
    }

    fn tac_trivial(&mut self) -> Result<(), String> {
        let g = self.goals[0].clone();
        let w = self.env.whnf(&g.ctx, &g.target).map_err(|e| e.0)?;
        if matches!(&w, Term::Const(n, _) if n == "True") {
            self.replace_goal(g.id, ProofBuilder::Complete(Term::c("True.intro")), vec![]);
            return Ok(());
        }
        if self.tac_refl().is_ok() {
            return Ok(());
        }
        if self.tac_assumption().is_ok() {
            return Ok(());
        }
        Err(format!("`trivial` could not close `{}`", g.display().target))
    }

    fn tac_split(&mut self) -> Result<(), String> {
        let g = self.goals[0].clone();
        let w = self.env.whnf(&g.ctx, &g.target).map_err(|e| e.0)?;
        let (head, args) = w.split_app();
        if let Term::Const(cname, _) = head {
            if cname == "And" && args.len() == 2 {
                let p = args[0].clone();
                let q = args[1].clone();
                let id1 = self.alloc_goal_id();
                let id2 = self.alloc_goal_id();
                let g1 = Goal {
                    id: id1,
                    ctx: g.ctx.clone(),
                    hyps: g.hyps.clone(),
                    target: p.clone(),
                };
                let g2 = Goal {
                    id: id2,
                    ctx: g.ctx.clone(),
                    hyps: g.hyps.clone(),
                    target: q.clone(),
                };
                let pf = ProofBuilder::apps(
                    ProofBuilder::Complete(Term::c("And.intro")),
                    vec![
                        ProofBuilder::Complete(p),
                        ProofBuilder::Complete(q),
                        ProofBuilder::Hole(id1),
                        ProofBuilder::Hole(id2),
                    ],
                );
                self.replace_goal(g.id, pf, vec![g1, g2]);
                return Ok(());
            }
            if cname == "True" && args.is_empty() {
                self.replace_goal(g.id, ProofBuilder::Complete(Term::c("True.intro")), vec![]);
                return Ok(());
            }
            if cname == "Eq" && args.len() == 3 {
                return self.tac_refl();
            }
        }
        Err(format!("`split` cannot split goal `{}`", g.display().target))
    }

    fn tac_or_side(&mut self, is_left: bool) -> Result<(), String> {
        let g = self.goals[0].clone();
        let w = self.env.whnf(&g.ctx, &g.target).map_err(|e| e.0)?;
        let (head, args) = w.split_app();
        let Term::Const(cname, _) = head else {
            return Err("`left`/`right` requires an `Or P Q` goal".into());
        };
        if cname != "Or" || args.len() != 2 {
            return Err("`left`/`right` requires an `Or P Q` goal".into());
        }
        let p = args[0].clone();
        let q = args[1].clone();
        let sub_id = self.alloc_goal_id();
        let sub_goal = Goal {
            id: sub_id,
            ctx: g.ctx.clone(),
            hyps: g.hyps.clone(),
            target: if is_left { p.clone() } else { q.clone() },
        };
        let ctor = if is_left { "Or.inl" } else { "Or.inr" };
        let pf = ProofBuilder::apps(
            ProofBuilder::Complete(Term::c(ctor)),
            vec![
                ProofBuilder::Complete(p),
                ProofBuilder::Complete(q),
                ProofBuilder::Hole(sub_id),
            ],
        );
        self.replace_goal(g.id, pf, vec![sub_goal]);
        Ok(())
    }

    fn tac_exfalso(&mut self) -> Result<(), String> {
        let g = self.goals[0].clone();
        let tsort = self.env.infer_sort(&g.ctx, &g.target).map_err(|e| e.0)?;
        let sub_id = self.alloc_goal_id();
        let sub_goal = Goal {
            id: sub_id,
            ctx: g.ctx.clone(),
            hyps: g.hyps.clone(),
            target: Term::c("False"),
        };
        let motive = Term::lam("_", Term::c("False"), g.target.lift(1, 0));
        let pf = ProofBuilder::apps(
            ProofBuilder::Complete(Term::Const("False.rec".into(), vec![tsort])),
            vec![ProofBuilder::Complete(motive), ProofBuilder::Hole(sub_id)],
        );
        self.replace_goal(g.id, pf, vec![sub_goal]);
        Ok(())
    }

    fn tac_apply(&mut self, expr_str: &str) -> Result<(), String> {
        let g = self.goals[0].clone();
        let f = self.parse_term_in_goal(&g, expr_str)?;
        let f_ty = self.env.infer_type(&g.ctx, &f).map_err(|e| e.0)?;
        // Unroll non-dependent Pi premises until codomain matches `g.target`!
        let mut cur_ty = f_ty;
        let mut subgoals = Vec::new();
        let mut arg_builders = Vec::new();
        for _ in 0..16 {
            if self
                .env
                .is_def_eq(&g.ctx, &cur_ty, &g.target)
                .unwrap_or(false)
            {
                let pf = ProofBuilder::apps(ProofBuilder::Complete(f), arg_builders);
                self.replace_goal(g.id, pf, subgoals);
                return Ok(());
            }
            let w = self.env.whnf(&g.ctx, &cur_ty).map_err(|e| e.0)?;
            let Term::Pi(_, dom, cod) = w else {
                break;
            };
            if cod.has_loose_bvar(0) {
                return Err(format!(
                    "`apply {}`: dependent premise requires explicit argument",
                    expr_str
                ));
            }
            let sub_id = self.alloc_goal_id();
            subgoals.push(Goal {
                id: sub_id,
                ctx: g.ctx.clone(),
                hyps: g.hyps.clone(),
                target: (*dom).clone(),
            });
            arg_builders.push(ProofBuilder::Hole(sub_id));
            cur_ty = cod.instantiate(&Term::c("True.intro")); // unused BVar 0
        }
        Err(format!(
            "`apply {}` conclusion does not match goal `{}`",
            expr_str,
            g.display().target
        ))
    }

    fn tac_cases(&mut self, hyp_name: &str) -> Result<(), String> {
        let g = self.goals[0].clone();
        let (hfv, hty_ref) = g
            .lookup_hyp(hyp_name)
            .ok_or_else(|| format!("`cases`: unknown hypothesis `{}`", hyp_name))?;
        let hty = self.env.whnf(&g.ctx, hty_ref).map_err(|e| e.0)?;
        let (head, args) = hty.split_app();
        let Term::Const(ind_name, _) = head else {
            return Err(format!("`cases {}`: hypothesis is not an inductive type", hyp_name));
        };
        let tsort = self.env.infer_sort(&g.ctx, &g.target).map_err(|e| e.0)?;
        match ind_name.as_str() {
            "False" => {
                let motive = Term::lam("_", Term::c("False"), g.target.lift(1, 0));
                let pf = Term::apps(
                    Term::Const("False.rec".into(), vec![tsort]),
                    [motive, Term::FVar(hfv)],
                );
                self.replace_goal(g.id, ProofBuilder::Complete(pf), vec![]);
                Ok(())
            }
            "And" if args.len() == 2 => {
                let p = args[0].clone();
                let q = args[1].clone();
                let mut ctx2 = g.ctx.clone();
                let n1 = g.fresh_name("hl");
                let fv1 = ctx2.push(n1.clone(), p.clone(), None);
                let mut hyps2 = g.hyps.clone();
                hyps2.push((n1.clone(), fv1, p.clone()));
                let n2 = Goal {
                    id: 0,
                    ctx: ctx2.clone(),
                    hyps: hyps2.clone(),
                    target: g.target.clone(),
                }
                .fresh_name("hr");
                let fv2 = ctx2.push(n2.clone(), q.clone(), None);
                hyps2.push((n2.clone(), fv2, q.clone()));
                let sub_id = self.alloc_goal_id();
                let sub_goal = Goal {
                    id: sub_id,
                    ctx: ctx2,
                    hyps: hyps2,
                    target: g.target.clone(),
                };
                let motive = Term::lam(
                    "_",
                    Term::apps(Term::c("And"), [p.clone(), q.clone()]),
                    g.target.lift(1, 0),
                );
                let minor = ProofBuilder::Lam {
                    name: n1,
                    dom: p.clone(),
                    fv: fv1,
                    body: Box::new(ProofBuilder::Lam {
                        name: n2,
                        dom: q.clone(),
                        fv: fv2,
                        body: Box::new(ProofBuilder::Hole(sub_id)),
                    }),
                };
                let pf = ProofBuilder::apps(
                    ProofBuilder::Complete(Term::Const("And.rec".into(), vec![tsort])),
                    vec![
                        ProofBuilder::Complete(p),
                        ProofBuilder::Complete(q),
                        ProofBuilder::Complete(motive),
                        minor,
                        ProofBuilder::Complete(Term::FVar(hfv)),
                    ],
                );
                self.replace_goal(g.id, pf, vec![sub_goal]);
                Ok(())
            }
            "Or" if args.len() == 2 => {
                if !tsort.is_zero() {
                    return Err(
                        "`cases` on `Or` cannot eliminate into non-`Prop` Type (large elimination forbidden)"
                            .into(),
                    );
                }
                let p = args[0].clone();
                let q = args[1].clone();
                let mut ctx_l = g.ctx.clone();
                let nl = g.fresh_name("hl");
                let fvl = ctx_l.push(nl.clone(), p.clone(), None);
                let mut hyps_l = g.hyps.clone();
                hyps_l.push((nl.clone(), fvl, p.clone()));
                let id_l = self.alloc_goal_id();
                let g_l = Goal {
                    id: id_l,
                    ctx: ctx_l,
                    hyps: hyps_l,
                    target: g.target.clone(),
                };

                let mut ctx_r = g.ctx.clone();
                let nr = g.fresh_name("hr");
                let fvr = ctx_r.push(nr.clone(), q.clone(), None);
                let mut hyps_r = g.hyps.clone();
                hyps_r.push((nr.clone(), fvr, q.clone()));
                let id_r = self.alloc_goal_id();
                let g_r = Goal {
                    id: id_r,
                    ctx: ctx_r,
                    hyps: hyps_r,
                    target: g.target.clone(),
                };

                let motive = Term::lam(
                    "_",
                    Term::apps(Term::c("Or"), [p.clone(), q.clone()]),
                    g.target.lift(1, 0),
                );
                let minor_l = ProofBuilder::Lam {
                    name: nl,
                    dom: p.clone(),
                    fv: fvl,
                    body: Box::new(ProofBuilder::Hole(id_l)),
                };
                let minor_r = ProofBuilder::Lam {
                    name: nr,
                    dom: q.clone(),
                    fv: fvr,
                    body: Box::new(ProofBuilder::Hole(id_r)),
                };
                let pf = ProofBuilder::apps(
                    ProofBuilder::Complete(Term::c("Or.rec")),
                    vec![
                        ProofBuilder::Complete(p),
                        ProofBuilder::Complete(q),
                        ProofBuilder::Complete(motive),
                        minor_l,
                        minor_r,
                        ProofBuilder::Complete(Term::FVar(hfv)),
                    ],
                );
                self.replace_goal(g.id, pf, vec![g_l, g_r]);
                Ok(())
            }
            "Nat" => self.tac_induction(hyp_name),
            _ => self.tac_induction(hyp_name),
        }
    }

    fn tac_induction(&mut self, var_name: &str) -> Result<(), String> {
        let g = self.goals[0].clone();
        let (xfv, xty_ref) = g
            .lookup_hyp(var_name)
            .ok_or_else(|| format!("`induction`: unknown variable `{}`", var_name))?;
        let xty = self.env.whnf(&g.ctx, xty_ref).map_err(|e| e.0)?;
        if matches!(&xty, Term::Const(n, _) if n == "Nat") {
            let tsort = self.env.infer_sort(&g.ctx, &g.target).map_err(|e| e.0)?;
            let nat = Term::c("Nat");
            let motive_body = g.target.abstract_fvar(xfv, 0);
            let motive = Term::lam(var_name, nat.clone(), motive_body.clone());

            // Base case: `motive_body[0 := Nat.zero]`
            let id_zero = self.alloc_goal_id();
            let g_zero = Goal {
                id: id_zero,
                ctx: g.ctx.clone(),
                hyps: g.hyps.clone(),
                target: motive_body.instantiate(&Term::c("Nat.zero")),
            };

            // Inductive step: `k : Nat`, `ih : motive_body[0 := k] ⊢ motive_body[0 := Nat.succ k]`
            let mut ctx_s = g.ctx.clone();
            let k_name = g.fresh_name("k");
            let k_fv = ctx_s.push(k_name.clone(), nat.clone(), None);
            let ih_ty = motive_body.instantiate(&Term::FVar(k_fv));
            let ih_name = g.fresh_name("ih");
            let ih_fv = ctx_s.push(ih_name.clone(), ih_ty.clone(), None);
            let mut hyps_s = g.hyps.clone();
            hyps_s.push((k_name.clone(), k_fv, nat.clone()));
            hyps_s.push((ih_name.clone(), ih_fv, ih_ty.clone()));
            let id_succ = self.alloc_goal_id();
            let g_succ = Goal {
                id: id_succ,
                ctx: ctx_s,
                hyps: hyps_s,
                target: motive_body.instantiate(&Term::app(Term::c("Nat.succ"), Term::FVar(k_fv))),
            };

            let minor_succ = ProofBuilder::Lam {
                name: k_name,
                dom: nat,
                fv: k_fv,
                body: Box::new(ProofBuilder::Lam {
                    name: ih_name,
                    dom: ih_ty,
                    fv: ih_fv,
                    body: Box::new(ProofBuilder::Hole(id_succ)),
                }),
            };

            let pf = ProofBuilder::apps(
                ProofBuilder::Complete(Term::Const("Nat.rec".into(), vec![tsort])),
                vec![
                    ProofBuilder::Complete(motive),
                    ProofBuilder::Hole(id_zero),
                    minor_succ,
                    ProofBuilder::Complete(Term::FVar(xfv)),
                ],
            );
            self.replace_goal(g.id, pf, vec![g_zero, g_succ]);
            return Ok(());
        }

        // Generic structural induction over ANY `@proof.inductive` registered in `KernelEnv`!
        let (head, ind_args) = xty.split_app();
        let Term::Const(ind_name, ind_levels) = head else {
            return Err(format!(
                "`induction {}`: expected an inductive type, found `{}`",
                var_name,
                pretty_term(&xty, &BTreeMap::new(), &[])
            ));
        };
        let rec_name = format!("{}.rec", ind_name);
        let Some(EnvEntry::Recursor(rinfo)) = self.env.entries.get(&rec_name).cloned() else {
            return Err(format!(
                "`induction {}`: no recursor `{}` registered in De Bruijn kernel",
                var_name, rec_name
            ));
        };
        if rinfo.num_indices != 0 || ind_args.len() != rinfo.num_params {
            return Err(format!(
                "`induction {}`: recursor `{}` expects {} params and 0 indices",
                var_name, rec_name, rinfo.num_params
            ));
        }
        let tsort = self.env.infer_sort(&g.ctx, &g.target).map_err(|e| e.0)?;
        let mut rec_levels = Vec::with_capacity(rinfo.level_params.len());
        if rinfo.elim_level_param.is_some() {
            rec_levels.push(tsort);
        } else if !tsort.is_zero() {
            return Err(format!(
                "`induction {}`: `{}` is a non-subsingleton `Prop` inductive and cannot eliminate into `{:?}`",
                var_name, ind_name, tsort
            ));
        }
        rec_levels.extend(ind_levels.iter().cloned());

        let motive_body = g.target.abstract_fvar(xfv, 0);
        let motive = Term::lam(var_name, xty.clone(), motive_body);

        // Instantiate `rinfo.ty` with `rec_levels`, params, and `motive` to extract exact minor types.
        let mut cur_ty = rinfo.ty.subst_levels(&rinfo.level_params, &rec_levels);
        for p_arg in &ind_args {
            let Term::Pi(_, _, cod) = self.env.whnf(&g.ctx, &cur_ty).map_err(|e| e.0)? else {
                return Err(format!("`induction {}`: malformed recursor parameter telescope", var_name));
            };
            cur_ty = cod.instantiate(p_arg);
        }
        {
            let Term::Pi(_, _, cod) = self.env.whnf(&g.ctx, &cur_ty).map_err(|e| e.0)? else {
                return Err(format!("`induction {}`: missing recursor motive binder", var_name));
            };
            cur_ty = cod.instantiate(&motive);
        }

        let mut subgoals = Vec::with_capacity(rinfo.num_minors);
        let mut minor_builders = Vec::with_capacity(rinfo.num_minors);
        for m_idx in 0..rinfo.num_minors {
            let Term::Pi(_, m_dom, m_cod) = self.env.whnf(&g.ctx, &cur_ty).map_err(|e| e.0)? else {
                return Err(format!("`induction {}`: missing minor premise #{}", var_name, m_idx));
            };
            let mut sub_ctx = g.ctx.clone();
            let mut sub_hyps = g.hyps.clone();
            let mut binders: Vec<(String, Term, u64)> = Vec::new();
            let mut minor_cur = (*m_dom).clone();
            let rule = &rinfo.rules[m_idx];
            let expected_binders = rule.num_fields + rule.rec_field_positions.len();
            for b_i in 0..expected_binders {
                let Term::Pi(bname, bdom, bcod) = self.env.whnf(&sub_ctx, &minor_cur).map_err(|e| e.0)? else {
                    break;
                };
                let base = if bname.is_empty() || bname == "_" {
                    if b_i < rule.num_fields {
                        format!("f{}", b_i)
                    } else {
                        format!("ih{}", b_i - rule.num_fields)
                    }
                } else {
                    bname
                };
                let chosen = Goal {
                    id: 0,
                    ctx: sub_ctx.clone(),
                    hyps: sub_hyps.clone(),
                    target: Term::prop(),
                }
                .fresh_name(&base);
                let fv = sub_ctx.push(chosen.clone(), (*bdom).clone(), None);
                sub_hyps.push((chosen.clone(), fv, (*bdom).clone()));
                binders.push((chosen, (*bdom).clone(), fv));
                minor_cur = bcod.instantiate(&Term::FVar(fv));
            }
            let sub_id = self.alloc_goal_id();
            subgoals.push(Goal {
                id: sub_id,
                ctx: sub_ctx,
                hyps: sub_hyps,
                target: minor_cur,
            });
            let mut m_builder = ProofBuilder::Hole(sub_id);
            for (bname, bdom, fv) in binders.into_iter().rev() {
                m_builder = ProofBuilder::Lam {
                    name: bname,
                    dom: bdom,
                    fv,
                    body: Box::new(m_builder),
                };
            }
            minor_builders.push(m_builder);
            cur_ty = m_cod.instantiate(&Term::c("True.intro"));
        }

        let mut rec_args = Vec::with_capacity(ind_args.len() + 1 + minor_builders.len() + 1);
        for p_arg in ind_args {
            rec_args.push(ProofBuilder::Complete(p_arg.clone()));
        }
        rec_args.push(ProofBuilder::Complete(motive));
        rec_args.extend(minor_builders);
        rec_args.push(ProofBuilder::Complete(Term::FVar(xfv)));

        let pf = ProofBuilder::apps(
            ProofBuilder::Complete(Term::Const(rec_name, rec_levels)),
            rec_args,
        );
        self.replace_goal(g.id, pf, subgoals);
        Ok(())
    }

    fn tac_rewrite(&mut self, args: &[String]) -> Result<(), String> {
        let g = self.goals[0].clone();
        let (rev, h_expr) = if args.first().map(|s| s.as_str()) == Some("<-") {
            (true, args[1..].join(" "))
        } else {
            (false, args.join(" "))
        };
        if h_expr.is_empty() {
            return Err("`rewrite` requires an equality hypothesis".into());
        }
        let mut h_term = self.parse_term_in_goal(&g, &h_expr)?;
        let h_ty_raw = self.env.infer_type(&g.ctx, &h_term).map_err(|e| e.0)?;
        let mut h_w = self.env.whnf(&g.ctx, &h_ty_raw).map_err(|e| e.0)?;

        // Normalize target once so rewrite can match BOTH folded (`nat_add a b`) and unfolded
        // (`nat_add (succ k) b ~> succ (nat_add k b)`) forms!
        let norm_target = self.whnf_deep_eq(&g.ctx, &g.target);

        // If `h_term` is a universally quantified equality lemma `∀ (x1 : T1) ... (xk : Tk), Eq A lhs rhs`,
        // automatically instantiate its leading binders by matching `lhs` (or `rhs` for `<-`) against
        // subterms of `g.target` (first folded, then WHNF-unfolded)!
        if matches!(h_w, Term::Pi(_, _, _)) {
            let mut meta_ids: Vec<u64> = Vec::new();
            let mut meta_tys: Vec<Term> = Vec::new();
            let mut cur_ty = h_w.clone();
            let mut base_meta = 800_000 + (self.next_goal_id as u64) * 16;
            while let Term::Pi(_, dom, cod) = cur_ty {
                let mid = base_meta;
                base_meta += 1;
                meta_ids.push(mid);
                meta_tys.push(*dom);
                cur_ty = self
                    .env
                    .whnf(&g.ctx, &cod.instantiate(&Term::FVar(mid)))
                    .unwrap_or_else(|_| cod.instantiate(&Term::FVar(mid)));
            }
            let (phead, pargs) = cur_ty.split_app();
            if matches!(phead, Term::Const(c, _) if c == "Eq") && pargs.len() == 3 {
                let pat = if rev { pargs[2] } else { pargs[1] };
                let meta_set: BTreeSet<u64> = meta_ids.iter().copied().collect();
                let mut found_inst: Option<Vec<Term>> = None;
                for search_root in [&g.target, &norm_target] {
                    if let Some(bindings) =
                        find_pattern_instantiation(self.env, &g.ctx, pat, search_root, &meta_set)
                    {
                        if meta_ids.iter().all(|id| bindings.contains_key(id)) {
                            let args_vec: Vec<Term> =
                                meta_ids.iter().map(|id| bindings[id].clone()).collect();
                            let cand = Term::apps(h_term.clone(), args_vec.clone());
                            if let Ok(cty) = self.env.infer_type(&g.ctx, &cand) {
                                if let Ok(cw) = self.env.whnf(&g.ctx, &cty) {
                                    let (ch, ca) = cw.split_app();
                                    if matches!(ch, Term::Const(c, _) if c == "Eq") && ca.len() == 3 {
                                        h_term = cand;
                                        h_w = cw;
                                        found_inst = Some(args_vec);
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
                if found_inst.is_none() {
                    let _ = meta_tys;
                    return Err(format!(
                        "`rewrite {}`: could not infer arguments for quantified equality lemma against `{}` (try explicit args like `rewrite ({} ...)`)",
                        h_expr,
                        g.display().target,
                        h_expr
                    ));
                }
            }
        }

        let (head, eargs) = h_w.split_app();
        let Term::Const(cname, levels) = head else {
            return Err(format!("`rewrite {}`: expected an `Eq` proof", h_expr));
        };
        if cname != "Eq" || eargs.len() != 3 {
            return Err(format!("`rewrite {}`: expected `Eq A a b`", h_expr));
        }
        let u = levels.first().cloned().unwrap_or(Level::zero());
        let a_ty = eargs[0].clone();
        let lhs = eargs[1].clone();
        let rhs = eargs[2].clone();

        let (from, to, eq_proof) = if rev {
            // `rewrite <- h` replaces `rhs` with `lhs` using `h : Eq A lhs rhs` directly via `Eq.rec`!
            (rhs.clone(), lhs.clone(), h_term)
        } else {
            // `rewrite h` replaces `lhs` with `rhs`: build `sym h : Eq A rhs lhs` via `Eq.rec`,
            // then eliminate `sym h` so subgoal has `rhs` in place of `lhs`!
            let eq_c = Term::Const("Eq".into(), vec![u.clone()]);
            let refl_c = Term::Const("Eq.refl".into(), vec![u.clone()]);
            let sym_motive = Term::lam(
                "x",
                a_ty.clone(),
                Term::lam(
                    "_",
                    Term::apps(eq_c.clone(), [a_ty.lift(1, 0), lhs.lift(1, 0), Term::bvar(0)]),
                    Term::apps(eq_c, [a_ty.lift(2, 0), Term::bvar(1), lhs.lift(2, 0)]),
                ),
            );
            let sym_h = Term::apps(
                Term::Const("Eq.rec".into(), vec![Level::zero(), u.clone()]),
                [
                    a_ty.clone(),
                    lhs.clone(),
                    sym_motive,
                    Term::apps(refl_c, [a_ty.clone(), lhs.clone()]),
                    rhs.clone(),
                    h_term,
                ],
            );
            (lhs.clone(), rhs.clone(), sym_h)
        };

        // Abstract every occurrence of `from` first in folded `g.target`, and if not found,
        // in WHNF-unfolded `norm_target` (matching BOTH syntactic identity AND definitional equality!).
        let r_fv = 900_000 + self.next_goal_id as u64;
        let mut replaced_count = 0usize;
        let mut abstracted = replace_subterm_with_fvar(
            self.env,
            &g.ctx,
            &g.target,
            &from,
            r_fv,
            &mut replaced_count,
        );
        if replaced_count == 0 {
            abstracted = replace_subterm_with_fvar(
                self.env,
                &g.ctx,
                &norm_target,
                &from,
                r_fv,
                &mut replaced_count,
            );
        }
        if replaced_count == 0 {
            return Err(format!(
                "`rewrite`: pattern `{}` not found in goal `{}`",
                pretty_term(&from, &BTreeMap::new(), &[]),
                g.display().target
            ));
        }
        let motive_inner = abstracted.abstract_fvar(r_fv, 0);
        let eq_c = Term::Const("Eq".into(), vec![u.clone()]);
        let tsort = self.env.infer_sort(&g.ctx, &g.target).map_err(|e| e.0)?;
        // Motive: `λ r : A. λ _ : Eq A to r. motive_inner[0 := r]` (lift all BVars by 1 over inner `_` binder!)
        let motive = Term::lam(
            "r",
            a_ty.clone(),
            Term::lam(
                "_",
                Term::apps(eq_c, [a_ty.lift(1, 0), to.lift(1, 0), Term::bvar(0)]),
                motive_inner.lift(1, 0),
            ),
        );
        let sub_id = self.alloc_goal_id();
        let sub_target = motive_inner.instantiate(&to);
        let sub_goal = Goal {
            id: sub_id,
            ctx: g.ctx.clone(),
            hyps: g.hyps.clone(),
            target: sub_target,
        };
        let pf = ProofBuilder::apps(
            ProofBuilder::Complete(Term::Const("Eq.rec".into(), vec![tsort, u])),
            vec![
                ProofBuilder::Complete(a_ty),
                ProofBuilder::Complete(to),
                ProofBuilder::Complete(motive),
                ProofBuilder::Hole(sub_id),
                ProofBuilder::Complete(from),
                ProofBuilder::Complete(eq_proof),
            ],
        );
        self.replace_goal(g.id, pf, vec![sub_goal]);
        Ok(())
    }

    fn simplify_nat_term(&self, ctx: &LocalCtx, t: &Term) -> Term {
        match t {
            Term::App(_, _) => {
                let (head, args) = t.split_app();
                let s_args: Vec<Term> = args
                    .iter()
                    .map(|a| self.simplify_nat_term(ctx, a))
                    .collect();
                if let Term::Const(c, _) = head {
                    if c == "nat_add" && s_args.len() == 2 {
                        match &s_args[0] {
                            Term::Const(z, _) if z == "Nat.zero" => return s_args[1].clone(),
                            Term::App(sf, inner)
                                if matches!(sf.as_ref(), Term::Const(s, _) if s == "Nat.succ") =>
                            {
                                let rec = self.simplify_nat_term(
                                    ctx,
                                    &Term::apps(
                                        Term::c("nat_add"),
                                        [inner.as_ref().clone(), s_args[1].clone()],
                                    ),
                                );
                                return Term::app(Term::c("Nat.succ"), rec);
                            }
                            _ => return Term::apps(head.clone(), s_args),
                        }
                    }
                    if c == "nat_mul" && s_args.len() == 2 {
                        match &s_args[0] {
                            Term::Const(z, _) if z == "Nat.zero" => return Term::c("Nat.zero"),
                            Term::App(sf, inner)
                                if matches!(sf.as_ref(), Term::Const(s, _) if s == "Nat.succ") =>
                            {
                                let prod = self.simplify_nat_term(
                                    ctx,
                                    &Term::apps(
                                        Term::c("nat_mul"),
                                        [inner.as_ref().clone(), s_args[1].clone()],
                                    ),
                                );
                                return self.simplify_nat_term(
                                    ctx,
                                    &Term::apps(Term::c("nat_add"), [prod, s_args[1].clone()]),
                                );
                            }
                            _ => return Term::apps(head.clone(), s_args),
                        }
                    }
                }
                let s_head = self.simplify_nat_term(ctx, head);
                Term::apps(s_head, s_args)
            }
            other => other.clone(),
        }
    }

    fn whnf_deep_eq(&self, ctx: &LocalCtx, t: &Term) -> Term {
        let w = self.env.whnf(ctx, t).unwrap_or_else(|_| t.clone());
        let (head, args) = w.split_app();
        if let Term::Const(c, ls) = head {
            if c == "Eq" && args.len() == 3 {
                let a = args[0].clone();
                let l = self.simplify_nat_term(ctx, args[1]);
                let r = self.simplify_nat_term(ctx, args[2]);
                if l != *args[1] || r != *args[2] {
                    return Term::apps(Term::Const(c.clone(), ls.clone()), [a, l, r]);
                }
                let lw = self.env.whnf(ctx, args[1]).unwrap_or_else(|_| args[1].clone());
                let rw = self.env.whnf(ctx, args[2]).unwrap_or_else(|_| args[2].clone());
                return Term::apps(Term::Const(c.clone(), ls.clone()), [a, lw, rw]);
            }
        }
        w
    }

    fn tac_simp(&mut self, args: &[String]) -> Result<(), String> {
        // Apply any requested `[h1, h2]` rewrites first (ignoring non-matching hints)
        for a in args {
            let clean = a.trim_matches(|c| c == '[' || c == ']' || c == ',');
            if !clean.is_empty() {
                let _ = self.tac_rewrite(&[clean.to_string()]);
            }
        }
        if self.goals.is_empty() {
            return Ok(());
        }
        if self.tac_trivial().is_ok() {
            return Ok(());
        }
        // Otherwise simplify active goal's Eq sides via WHNF in place!
        let g = self.goals[0].clone();
        let norm = self.whnf_deep_eq(&g.ctx, &g.target);
        if norm != g.target
            && self
                .env
                .is_def_eq(&g.ctx, &norm, &g.target)
                .unwrap_or(false)
        {
            self.goals[0].target = norm;
            let _ = self.tac_trivial();
            return Ok(());
        }
        Err(format!("`simp` made no progress on `{}`", g.display().target))
    }

    fn tac_have(&mut self, args: &[String]) -> Result<(), String> {
        // Syntax: `have h : Ty`
        let joined = args.join(" ");
        let Some((lhs, rhs)) = joined.split_once(':') else {
            return Err("`have` expects syntax `have <name> : <Type>`".into());
        };
        let name = lhs.trim().to_string();
        if name.is_empty() {
            return Err("`have` requires a hypothesis name before `:`".into());
        }
        let g = self.goals[0].clone();
        let hty = self.parse_term_in_goal(&g, rhs.trim())?;
        let _ = self.env.infer_sort(&g.ctx, &hty).map_err(|e| e.0)?;
        let id_prove = self.alloc_goal_id();
        let g_prove = Goal {
            id: id_prove,
            ctx: g.ctx.clone(),
            hyps: g.hyps.clone(),
            target: hty.clone(),
        };
        let mut ctx2 = g.ctx.clone();
        let fv = ctx2.push(name.clone(), hty.clone(), None);
        let mut hyps2 = g.hyps.clone();
        hyps2.push((name.clone(), fv, hty.clone()));
        let id_cont = self.alloc_goal_id();
        let g_cont = Goal {
            id: id_cont,
            ctx: ctx2,
            hyps: hyps2,
            target: g.target.clone(),
        };
        self.replace_goal(
            g.id,
            ProofBuilder::Let {
                name,
                ty: hty,
                fv,
                val: Box::new(ProofBuilder::Hole(id_prove)),
                body: Box::new(ProofBuilder::Hole(id_cont)),
            },
            vec![g_prove, g_cont],
        );
        Ok(())
    }

    fn tac_exists(&mut self, witness_str: &str) -> Result<(), String> {
        let g = self.goals[0].clone();
        let w_term = self.parse_term_in_goal(&g, witness_str)?;
        let t_w = self.env.whnf(&g.ctx, &g.target).map_err(|e| e.0)?;
        let (head, args) = t_w.split_app();
        if let Term::Const(cname, levels) = head {
            if cname == "Exists" && args.len() == 2 {
                let a_ty = args[0].clone();
                let pred = args[1].clone();
                self.env
                    .check_type(&g.ctx, &w_term, &a_ty)
                    .map_err(|e| e.0)?;
                let sub_id = self.alloc_goal_id();
                let sub_goal = Goal {
                    id: sub_id,
                    ctx: g.ctx.clone(),
                    hyps: g.hyps.clone(),
                    target: Term::app(pred.clone(), w_term.clone()),
                };
                let pf = ProofBuilder::apps(
                    ProofBuilder::Complete(Term::Const("Exists.intro".into(), levels.clone())),
                    vec![
                        ProofBuilder::Complete(a_ty),
                        ProofBuilder::Complete(pred),
                        ProofBuilder::Complete(w_term),
                        ProofBuilder::Hole(sub_id),
                    ],
                );
                self.replace_goal(g.id, pf, vec![sub_goal]);
                return Ok(());
            }
        }
        Err("`exists` requires an `Exists A P` goal".into())
    }

    fn tac_calc(&mut self, args: &[String]) -> Result<(), String> {
        // Syntax: `calc <mid>` — splits `Eq A lhs rhs` via transitivity into `Eq A lhs mid` and `Eq A mid rhs`!
        let mid_str = args.join(" ");
        if mid_str.is_empty() {
            return Err("`calc` requires an intermediate term".into());
        }
        let g = self.goals[0].clone();
        let mid = self.parse_term_in_goal(&g, &mid_str)?;
        let w = self.env.whnf(&g.ctx, &g.target).map_err(|e| e.0)?;
        let (head, eargs) = w.split_app();
        let Term::Const(cname, levels) = head else {
            return Err("`calc` requires an equality goal `Eq A lhs rhs`".into());
        };
        if cname != "Eq" || eargs.len() != 3 {
            return Err("`calc` requires an equality goal `Eq A lhs rhs`".into());
        }
        let u = levels.first().cloned().unwrap_or(Level::zero());
        let a_ty = eargs[0].clone();
        let lhs = eargs[1].clone();
        let rhs = eargs[2].clone();
        self.env.check_type(&g.ctx, &mid, &a_ty).map_err(|e| e.0)?;
        let eq_c = Term::Const("Eq".into(), vec![u.clone()]);
        // Eq.rec.{0, u} A mid (λ x _. Eq A lhs x) <h1 : Eq A lhs mid> rhs <h2 : Eq A mid rhs>
        let motive = Term::lam(
            "x",
            a_ty.clone(),
            Term::lam(
                "_",
                Term::apps(eq_c.clone(), [a_ty.lift(1, 0), mid.lift(1, 0), Term::bvar(0)]),
                Term::apps(eq_c.clone(), [a_ty.lift(2, 0), lhs.lift(2, 0), Term::bvar(1)]),
            ),
        );
        let id1 = self.alloc_goal_id();
        let id2 = self.alloc_goal_id();
        let g1 = Goal {
            id: id1,
            ctx: g.ctx.clone(),
            hyps: g.hyps.clone(),
            target: Term::apps(eq_c.clone(), [a_ty.clone(), lhs, mid.clone()]),
        };
        let g2 = Goal {
            id: id2,
            ctx: g.ctx.clone(),
            hyps: g.hyps.clone(),
            target: Term::apps(eq_c, [a_ty.clone(), mid.clone(), rhs.clone()]),
        };
        let pf = ProofBuilder::apps(
            ProofBuilder::Complete(Term::Const("Eq.rec".into(), vec![Level::zero(), u])),
            vec![
                ProofBuilder::Complete(a_ty),
                ProofBuilder::Complete(mid),
                ProofBuilder::Complete(motive),
                ProofBuilder::Hole(id1),
                ProofBuilder::Complete(rhs),
                ProofBuilder::Hole(id2),
            ],
        );
        self.replace_goal(g.id, pf, vec![g1, g2]);
        Ok(())
    }

    fn tac_omega(&mut self) -> Result<(), String> {
        // Proof-producing Nat/LIA decision procedure:
        // 1. Try definitional equality / WHNF `refl` (solves all ground Nat arithmetic & `0 + n = n`)
        if self.tac_trivial().is_ok() {
            return Ok(());
        }
        // 2. Try rewriting with any `Eq` hypotheses in context (handles inductive step `ih`)
        let eq_hyps: Vec<String> = self.goals[0]
            .hyps
            .iter()
            .filter_map(|(n, _, ty)| {
                let w = self.env.whnf(&self.goals[0].ctx, ty).ok()?;
                let (h, args) = w.split_app();
                if matches!(h, Term::Const(c, _) if c == "Eq") && args.len() == 3 {
                    Some(n.clone())
                } else {
                    None
                }
            })
            .collect();
        for hn in eq_hyps {
            if self.tac_rewrite(&[hn.clone()]).is_ok() && self.tac_refl().is_ok() {
                return Ok(());
            }
        }
        // 3. Try structural induction on a `Nat` variable in context + auto-rewrite `ih` + `refl`!
        let nat_vars: Vec<String> = self.goals[0]
            .hyps
            .iter()
            .filter_map(|(n, _, ty)| {
                let w = self.env.whnf(&self.goals[0].ctx, ty).ok()?;
                if matches!(w, Term::Const(c, _) if c == "Nat") {
                    Some(n.clone())
                } else {
                    None
                }
            })
            .collect();
        for nv in nat_vars {
            let saved_goals = self.goals.clone();
            let saved_next = self.next_goal_id;
            // Only attempt if top goal is a single goal we can test cleanly
            if saved_goals.len() == 1 {
                let mut probe = TacticEngine::new_with_ctx(
                    self.env,
                    saved_goals[0].ctx.clone(),
                    saved_goals[0].hyps.clone(),
                    saved_goals[0].target.clone(),
                );
                if probe.tac_induction(&nv).is_ok()
                    && probe.tac_refl().is_ok()
                    && probe.tac_rewrite(&["ih".into()]).is_ok()
                    && probe.tac_refl().is_ok()
                {
                    if let Ok(pf) = probe.finish() {
                        let g0 = self.goals[0].clone();
                        if self.env.check_type(&g0.ctx, &pf, &g0.target).is_ok() {
                            self.replace_goal(g0.id, ProofBuilder::Complete(pf), vec![]);
                            return Ok(());
                        }
                    }
                }
                self.next_goal_id = saved_next;
            }
        }
        Err(format!("`omega` could not discharge `{}`", self.goals[0].display().target))
    }

    fn tac_ring(&mut self) -> Result<(), String> {
        self.tac_omega()
            .map_err(|_| format!("`ring` could not normalize `{}`", self.goals[0].display().target))
    }

    fn tac_smt_cert(&mut self) -> Result<(), String> {
        self.tac_omega().map_err(|_| {
            format!(
                "`smt_cert` requires a kernel-verifiable witness for `{}`",
                self.goals[0].display().target
            )
        })
    }

    pub fn finish(self) -> Result<Term, String> {
        if !self.goals.is_empty() {
            return Err(format!(
                "{} open proof goal(s) remain: `{}`",
                self.goals.len(),
                self.goals[0].display().target
            ));
        }
        self.builder.build()
    }
}

fn match_pattern_meta(
    env: &KernelEnv,
    ctx: &LocalCtx,
    pat: &Term,
    target: &Term,
    metas: &BTreeSet<u64>,
    bindings: &mut BTreeMap<u64, Term>,
) -> bool {
    if let Term::FVar(id) = pat {
        if metas.contains(id) {
            if let Some(prev) = bindings.get(id) {
                return prev == target || env.is_def_eq(ctx, prev, target).unwrap_or(false);
            }
            bindings.insert(*id, target.clone());
            return true;
        }
    }
    if pat == target {
        return true;
    }
    match (pat, target) {
        (Term::App(pf, pa), Term::App(tf, ta)) => {
            let saved = bindings.clone();
            if match_pattern_meta(env, ctx, pf, tf, metas, bindings)
                && match_pattern_meta(env, ctx, pa, ta, metas, bindings)
            {
                return true;
            }
            *bindings = saved;
            false
        }
        (Term::Const(pn, _), Term::Const(tn, _)) if pn == tn => true,
        _ => false,
    }
}

fn find_pattern_instantiation(
    env: &KernelEnv,
    ctx: &LocalCtx,
    pat: &Term,
    root: &Term,
    metas: &BTreeSet<u64>,
) -> Option<BTreeMap<u64, Term>> {
    if !root.has_loose_bvar(0) {
        let mut bindings = BTreeMap::new();
        if match_pattern_meta(env, ctx, pat, root, metas, &mut bindings)
            && metas.iter().all(|m| bindings.contains_key(m))
        {
            return Some(bindings);
        }
    }
    match root {
        Term::App(f, a) => find_pattern_instantiation(env, ctx, pat, f, metas)
            .or_else(|| find_pattern_instantiation(env, ctx, pat, a, metas)),
        Term::Lam(_, ty, b) | Term::Pi(_, ty, b) => {
            find_pattern_instantiation(env, ctx, pat, ty, metas)
                .or_else(|| find_pattern_instantiation(env, ctx, pat, b, metas))
        }
        Term::Let(_, ty, v, b) => find_pattern_instantiation(env, ctx, pat, ty, metas)
            .or_else(|| find_pattern_instantiation(env, ctx, pat, v, metas))
            .or_else(|| find_pattern_instantiation(env, ctx, pat, b, metas)),
        _ => None,
    }
}

fn replace_subterm_with_fvar(
    env: &KernelEnv,
    ctx: &LocalCtx,
    term: &Term,
    needle: &Term,
    fv: u64,
    count: &mut usize,
) -> Term {
    if term == needle || (!term.has_loose_bvar(0) && env.is_def_eq(ctx, term, needle).unwrap_or(false)) {
        *count += 1;
        return Term::FVar(fv);
    }
    match term {
        Term::App(f, a) => Term::App(
            Box::new(replace_subterm_with_fvar(env, ctx, f, needle, fv, count)),
            Box::new(replace_subterm_with_fvar(env, ctx, a, needle, fv, count)),
        ),
        Term::Lam(n, ty, b) => Term::Lam(
            n.clone(),
            Box::new(replace_subterm_with_fvar(env, ctx, ty, needle, fv, count)),
            Box::new(replace_subterm_with_fvar(env, ctx, b, needle, fv, count)),
        ),
        Term::Pi(n, ty, b) => Term::Pi(
            n.clone(),
            Box::new(replace_subterm_with_fvar(env, ctx, ty, needle, fv, count)),
            Box::new(replace_subterm_with_fvar(env, ctx, b, needle, fv, count)),
        ),
        Term::Let(n, ty, v, b) => Term::Let(
            n.clone(),
            Box::new(replace_subterm_with_fvar(env, ctx, ty, needle, fv, count)),
            Box::new(replace_subterm_with_fvar(env, ctx, v, needle, fv, count)),
            Box::new(replace_subterm_with_fvar(env, ctx, b, needle, fv, count)),
        ),
        _ => term.clone(),
    }
}

fn tokenize_tactic_term(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    for ch in s.chars() {
        if ch.is_whitespace() {
            if !cur.is_empty() {
                out.push(std::mem::take(&mut cur));
            }
        } else if ch == '(' || ch == ')' || ch == ',' {
            if !cur.is_empty() {
                out.push(std::mem::take(&mut cur));
            }
            out.push(ch.to_string());
        } else {
            cur.push(ch);
        }
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

/// Runs a full sequence of `ProofTacticStep`s against `target` in `env`, recording exact
/// before/after `GoalDisplay` trace snapshots and kernel-checking the resulting De Bruijn term!
pub fn run_proof_script(
    env: &KernelEnv,
    theorem_name: &str,
    target: &Term,
    steps: &[ProofTacticStep],
) -> ProofScriptResult {
    let mut eng = TacticEngine::new(env, target.clone());
    let initial_goals = eng.display_goals();
    let goal_type_pretty = pretty_term(target, &BTreeMap::new(), &[]);
    let mut trace = Vec::with_capacity(steps.len());

    for (idx, st) in steps.iter().enumerate() {
        let before = eng.display_goals();
        match eng.apply_step(&st.tactic, &st.args) {
            Ok(()) => {
                let after = eng.display_goals();
                trace.push(TacticTraceStep {
                    step_index: idx,
                    tactic: if st.args.is_empty() {
                        st.tactic.clone()
                    } else {
                        format!("{} {}", st.tactic, st.args.join(" "))
                    },
                    span: st.span,
                    goals_before: before,
                    goals_after: after,
                    error: None,
                });
            }
            Err(err) => {
                let after = eng.display_goals();
                trace.push(TacticTraceStep {
                    step_index: idx,
                    tactic: if st.args.is_empty() {
                        st.tactic.clone()
                    } else {
                        format!("{} {}", st.tactic, st.args.join(" "))
                    },
                    span: st.span,
                    goals_before: before,
                    goals_after: after.clone(),
                    error: Some(err.clone()),
                });
                return ProofScriptResult {
                    ok: false,
                    theorem_name: theorem_name.to_string(),
                    goal_type_pretty,
                    proof_term: None,
                    initial_goals,
                    remaining_goals: after,
                    trace,
                    error: Some(err),
                };
            }
        }
    }

    let remaining_goals = eng.display_goals();
    match eng.finish() {
        Ok(pf) => match env.check_type(&LocalCtx::default(), &pf, target) {
            Ok(()) => ProofScriptResult {
                ok: true,
                theorem_name: theorem_name.to_string(),
                goal_type_pretty,
                proof_term: Some(pf),
                initial_goals,
                remaining_goals: Vec::new(),
                trace,
                error: None,
            },
            Err(ke) => ProofScriptResult {
                ok: false,
                theorem_name: theorem_name.to_string(),
                goal_type_pretty,
                proof_term: None,
                initial_goals,
                remaining_goals,
                trace,
                error: Some(format!("De Bruijn kernel rejected elaborated proof: {}", ke)),
            },
        },
        Err(msg) => ProofScriptResult {
            ok: false,
            theorem_name: theorem_name.to_string(),
            goal_type_pretty,
            proof_term: None,
            initial_goals,
            remaining_goals,
            trace,
            error: Some(msg),
        },
    }
}

// =================================================================================================
// 4. Bridge: Translate Taut `proof fn` Contracts + `proof { ... }` Blocks into KernelEnv Goals
// =================================================================================================

/// Builds a `KernelEnv` preloaded with the standard dependent prelude (`Nat`, `Eq`, `False`, `True`,
/// `And`, `Or`, `nat_add`, `nat_mul`, `Exists`) for checking `proof fn` theorems and LSP Goal Panels.
pub fn build_default_proof_kernel_env() -> KernelEnv {
    let mut env = KernelEnv::new();
    let _ = env.add_std_prelude();
    let nat = Term::c("Nat");
    // `nat_add : Nat -> Nat -> Nat`
    let nat_add_val = Term::lam(
        "m",
        nat.clone(),
        Term::lam(
            "n",
            nat.clone(),
            Term::apps(
                Term::c_levels("Nat.rec", vec![Level::one()]),
                [
                    Term::lam("_", nat.clone(), nat.clone()),
                    Term::bvar(0),
                    Term::lam(
                        "_",
                        nat.clone(),
                        Term::lam("ih", nat.clone(), Term::app(Term::c("Nat.succ"), Term::bvar(0))),
                    ),
                    Term::bvar(1),
                ],
            ),
        ),
    );
    let _ = env.add_def(DefDecl {
        name: "nat_add".into(),
        level_params: vec![],
        ty: Term::arrow(nat.clone(), Term::arrow(nat.clone(), nat.clone())),
        val: nat_add_val,
        is_theorem: false,
    });
    // `nat_mul : Nat -> Nat -> Nat`
    let nat_mul_val = Term::lam(
        "m",
        nat.clone(),
        Term::lam(
            "n",
            nat.clone(),
            Term::apps(
                Term::c_levels("Nat.rec", vec![Level::one()]),
                [
                    Term::lam("_", nat.clone(), nat.clone()),
                    Term::c("Nat.zero"),
                    Term::lam(
                        "_",
                        nat.clone(),
                        Term::lam(
                            "ih",
                            nat.clone(),
                            Term::apps(Term::c("nat_add"), [Term::bvar(0), Term::bvar(2)]),
                        ),
                    ),
                    Term::bvar(1),
                ],
            ),
        ),
    );
    let _ = env.add_def(DefDecl {
        name: "nat_mul".into(),
        level_params: vec![],
        ty: Term::arrow(nat.clone(), Term::arrow(nat.clone(), nat.clone())),
        val: nat_mul_val,
        is_theorem: false,
    });
    // `Exists : Π (A : Type 0) (P : A -> Prop), Prop` with `Exists.intro`
    let _ = env.add_inductive(crate::dep_kernel::InductiveDecl {
        name: "Exists".into(),
        level_params: vec![],
        num_params: 2,
        ty: Term::pi(
            "A",
            Term::type0(),
            Term::pi("P", Term::arrow(Term::bvar(0), Term::prop()), Term::prop()),
        ),
        ctors: vec![crate::dep_kernel::CtorDecl {
            name: "Exists.intro".into(),
            ty: Term::pi(
                "A",
                Term::type0(),
                Term::pi(
                    "P",
                    Term::arrow(Term::bvar(0), Term::prop()),
                    Term::pi(
                        "w",
                        Term::bvar(1),
                        Term::arrow(
                            Term::app(Term::bvar(1), Term::bvar(0)),
                            Term::apps(Term::c("Exists"), [Term::bvar(2), Term::bvar(1)]),
                        ),
                    ),
                ),
            ),
        }],
    });
    // `nat_le : Nat -> Nat -> Prop := λ a b, Exists Nat (λ k, Eq Nat (nat_add a k) b)`
    let nat_le_val = Term::lam(
        "a",
        nat.clone(),
        Term::lam(
            "b",
            nat.clone(),
            Term::apps(
                Term::c("Exists"),
                [
                    nat.clone(),
                    Term::lam(
                        "k",
                        nat.clone(),
                        Term::apps(
                            Term::c_levels("Eq", vec![Level::zero()]),
                            [
                                nat.clone(),
                                Term::apps(Term::c("nat_add"), [Term::bvar(2), Term::bvar(0)]),
                                Term::bvar(1),
                            ],
                        ),
                    ),
                ],
            ),
        ),
    );
    let _ = env.add_def(DefDecl {
        name: "nat_le".into(),
        level_params: vec![],
        ty: Term::arrow(nat.clone(), Term::arrow(nat.clone(), Term::prop())),
        val: nat_le_val,
        is_theorem: false,
    });
    env
}

fn parse_universe_level_arg(raw: &str, level_params: &mut Vec<String>) -> Level {
    if let Ok(k) = raw.parse::<u32>() {
        Level::from_nat(k)
    } else {
        if !level_params.iter().any(|p| p == raw) {
            level_params.push(raw.to_string());
        }
        Level::param(raw)
    }
}

/// Translates a Taut `TypeExpr` into a dependent-kernel `Term` (supporting `Prop`, `Type`,
/// `Type0`, `Type1`, `Type2`, universe-polymorphic `Type[u]`, and user `@proof.inductive` families).
/// Strictly Fail-Closed: returns `Err` on any type outside the Layer-3 dependent kernel universe.
fn taut_ty_to_kernel_term_env(
    ty: &TypeExpr,
    bvars: &[String],
    env: Option<&KernelEnv>,
    level_params: &mut Vec<String>,
    self_ind: Option<(&str, &[String])>,
) -> Result<Term, String> {
    match ty {
        TypeExpr::Named { name, args, .. } => {
            if let Some(pos) = bvars.iter().rposition(|b| b == name) {
                return Ok(Term::bvar((bvars.len() - 1 - pos) as u32));
            }
            match name.as_str() {
                "Nat" | "Int" | "UInt64" | "Int64" => Ok(Term::c("Nat")),
                "Prop" => Ok(Term::prop()),
                "Type" | "Type0" => {
                    if args.is_empty() {
                        Ok(Term::type0())
                    } else if args.len() == 1 {
                        if let TypeExpr::Named { name: uarg, args: ua, .. } = &args[0]
                            && ua.is_empty()
                        {
                            let lvl = parse_universe_level_arg(uarg, level_params);
                            return Ok(Term::type_u(lvl));
                        }
                        Err(format!(
                            "invalid universe argument in `{}` (expected `Type[u]` or `Type[0]`)",
                            ty.display_name()
                        ))
                    } else {
                        Err(format!(
                            "universe `Type` accepts at most 1 level parameter, got {}",
                            args.len()
                        ))
                    }
                }
                "Type1" => Ok(Term::Sort(Level::from_nat(2))),
                "Type2" => Ok(Term::Sort(Level::from_nat(3))),
                "True" => Ok(Term::c("True")),
                "False" => Ok(Term::c("False")),
                "And" if args.len() == 2 => Ok(Term::apps(
                    Term::c("And"),
                    [
                        taut_ty_to_kernel_term_env(&args[0], bvars, env, level_params, self_ind)?,
                        taut_ty_to_kernel_term_env(&args[1], bvars, env, level_params, self_ind)?,
                    ],
                )),
                "Or" if args.len() == 2 => Ok(Term::apps(
                    Term::c("Or"),
                    [
                        taut_ty_to_kernel_term_env(&args[0], bvars, env, level_params, self_ind)?,
                        taut_ty_to_kernel_term_env(&args[1], bvars, env, level_params, self_ind)?,
                    ],
                )),
                other => {
                    let short = other.rsplit('.').next().unwrap_or(other);
                    let levels: Vec<Level> = if let Some((sname, slp)) = self_ind
                        && sname == short
                    {
                        slp.iter().map(|u| Level::param(u.clone())).collect()
                    } else if let Some(e) = env
                        && let Some(entry) = e.entries.get(short)
                    {
                        let lcount = match entry {
                            EnvEntry::Def { level_params: lp, .. }
                            | EnvEntry::Inductive { level_params: lp, .. }
                            | EnvEntry::Ctor { level_params: lp, .. } => lp.len(),
                            EnvEntry::Recursor(r) => r.level_params.len(),
                        };
                        (0..lcount)
                            .map(|i| {
                                level_params
                                    .get(i)
                                    .map(|u| Level::param(u.clone()))
                                    .unwrap_or_else(Level::zero)
                            })
                            .collect()
                    } else {
                        Vec::new()
                    };
                    let mut head = Term::Const(short.to_string(), levels);
                    for a in args {
                        head = Term::app(
                            head,
                            taut_ty_to_kernel_term_env(a, bvars, env, level_params, self_ind)?,
                        );
                    }
                    Ok(head)
                }
            }
        }
        TypeExpr::Fn { params, ret, .. } => {
            // Non-dependent function arrow `fn(T1, ..., Tk) R`: each param lifts inner bvars via `Term::arrow`.
            let mut acc = match ret.as_deref() {
                Some(r) => taut_ty_to_kernel_term_env(r, bvars, env, level_params, self_ind)?,
                None => Term::prop(),
            };
            for p in params.iter().rev() {
                let pterm = taut_ty_to_kernel_term_env(p, bvars, env, level_params, self_ind)?;
                acc = Term::arrow(pterm, acc);
            }
            Ok(acc)
        }
        other => Err(format!(
            "unsupported type `{}` in Layer-3 De Bruijn proof signature (fail-closed)",
            other.display_name()
        )),
    }
}

fn taut_ty_to_kernel_term(ty: &TypeExpr, bvars: &[String]) -> Result<Term, String> {
    let mut lp = Vec::new();
    taut_ty_to_kernel_term_env(ty, bvars, None, &mut lp, None)
}

/// Lowers a user-defined `@proof.inductive` `Item::Enum` into a `dep_kernel::InductiveDecl`
/// and registers it inside `env` (running strict positivity, universe-level, subsingleton,
/// and automatic `<Name>.rec` recursor + ι-reduction checks with ZERO Z3 dependency).
pub fn register_proof_inductive_enum(
    env: &mut KernelEnv,
    ed: &EnumDecl,
    attr: &Attr,
) -> ProofScriptResult {
    let fail = |msg: String| ProofScriptResult {
        ok: false,
        theorem_name: ed.name.clone(),
        goal_type_pretty: format!("@proof.inductive {}", ed.name),
        proof_term: None,
        initial_goals: Vec::new(),
        remaining_goals: Vec::new(),
        trace: Vec::new(),
        error: Some(msg),
    };

    let mut level_params: Vec<String> = Vec::new();
    let mut target_sort = Term::type0();
    if let Some(arg0) = attr.args.first() {
        let raw = match &arg0.value.kind {
            ExprKind::Str(s) | ExprKind::Ident(s) => Some(s.clone()),
            ExprKind::Int(n) if *n >= 0 => Some(n.to_string()),
            _ => None,
        };
        match raw.as_deref() {
            Some("Prop") => target_sort = Term::prop(),
            Some("Type") | Some("Type0") | Some("0") => target_sort = Term::type0(),
            Some("Type1") | Some("1") => target_sort = Term::Sort(Level::from_nat(2)),
            Some("Type2") | Some("2") => target_sort = Term::Sort(Level::from_nat(3)),
            Some(u) if !u.is_empty() => {
                let lvl = parse_universe_level_arg(u, &mut level_params);
                target_sort = Term::type_u(lvl);
            }
            _ => {
                return fail(format!(
                    "@proof.inductive on `{}` expects optional universe arg (`\"Prop\"`, `\"Type\"`, or universe param `\"u\"`)",
                    ed.name
                ));
            }
        }
    }

    let param_sort = if let Some(u0) = level_params.first() {
        Term::type_u(Level::param(u0.clone()))
    } else {
        Term::type0()
    };

    let mut ind_ty = target_sort;
    for tp in ed.type_params.iter().rev() {
        ind_ty = Term::pi(tp.clone(), param_sort.clone(), ind_ty);
    }

    let ind_levels: Vec<Level> = level_params
        .iter()
        .map(|u| Level::param(u.clone()))
        .collect();
    let mut ctors = Vec::with_capacity(ed.variants.len());
    for v in &ed.variants {
        let mut bvars: Vec<String> = ed.type_params.clone();
        let mut field_tys: Vec<Term> = Vec::with_capacity(v.fields.len());
        let self_lps = level_params.clone();
        for fty in &v.fields {
            let kt = match taut_ty_to_kernel_term_env(
                &fty.ty,
                &bvars,
                Some(env),
                &mut level_params,
                Some((&ed.name, &self_lps)),
            ) {
                Ok(t) => t,
                Err(e) => return fail(e),
            };
            field_tys.push(kt);
            bvars.push("_".into());
        }
        let n_params = ed.type_params.len();
        let n_fields = field_tys.len();
        let mut ret_ty = Term::Const(ed.name.clone(), ind_levels.clone());
        for p_i in 0..n_params {
            let bidx = (n_fields + n_params - 1 - p_i) as u32;
            ret_ty = Term::app(ret_ty, Term::bvar(bidx));
        }
        let mut ctor_ty = ret_ty;
        for (f_i, ft) in field_tys.into_iter().enumerate().rev() {
            ctor_ty = Term::pi(format!("f{}", f_i), ft, ctor_ty);
        }
        for tp in ed.type_params.iter().rev() {
            ctor_ty = Term::pi(tp.clone(), param_sort.clone(), ctor_ty);
        }
        ctors.push(CtorDecl {
            name: format!("{}.{}", ed.name, v.name),
            ty: ctor_ty,
        });
    }

    let decl = InductiveDecl {
        name: ed.name.clone(),
        level_params: level_params.clone(),
        num_params: ed.type_params.len(),
        ty: ind_ty.clone(),
        ctors,
    };
    let pretty_ty = pretty_term(&ind_ty, &BTreeMap::new(), &[]);
    match env.add_inductive(decl) {
        Ok(()) => ProofScriptResult {
            ok: true,
            theorem_name: ed.name.clone(),
            goal_type_pretty: format!("inductive {} : {}", ed.name, pretty_ty),
            proof_term: Some(Term::Const(ed.name.clone(), ind_levels)),
            initial_goals: Vec::new(),
            remaining_goals: Vec::new(),
            trace: Vec::new(),
            error: None,
        },
        Err(ke) => fail(format!(
            "@proof.inductive `{}` rejected by De Bruijn kernel: {}",
            ed.name, ke
        )),
    }
}

/// Translates a Taut logical/arithmetic `Expr` (in `requires`/`ensures`) into a dependent-kernel `Term`.
/// Strictly Fail-Closed: NEVER silently substitutes `True` for unsupported operators or out-of-range literals.
pub fn taut_expr_to_kernel_term(expr: &Expr, bvars: &[String]) -> Result<Term, String> {
    taut_expr_to_kernel_term_typed(expr, bvars, &BTreeMap::new())
}

fn taut_expr_to_kernel_term_typed(
    expr: &Expr,
    bvars: &[String],
    var_eq_types: &BTreeMap<String, (usize, Term, Level)>,
) -> Result<Term, String> {
    match &expr.kind {
        ExprKind::Int(n) => {
            if *n < 0 {
                return Err(format!(
                    "negative integer literal `{}` is not valid in Layer-3 Peano `Nat` proof (fail-closed)",
                    n
                ));
            }
            if *n > 64 {
                return Err(format!(
                    "integer literal `{}` exceeds Layer-3 unary Peano limit (64) (fail-closed)",
                    n
                ));
            }
            let mut t = Term::c("Nat.zero");
            for _ in 0..*n {
                t = Term::app(Term::c("Nat.succ"), t);
            }
            Ok(t)
        }
        ExprKind::Bool(true) => Ok(Term::c("True")),
        ExprKind::Bool(false) => Ok(Term::c("False")),
        ExprKind::Ident(s) => {
            if let Some(pos) = bvars.iter().rposition(|b| b == s) {
                Ok(Term::bvar((bvars.len() - 1 - pos) as u32))
            } else {
                Ok(Term::c(s.as_str()))
            }
        }
        ExprKind::Unary { op: UnOp::Not, expr: inner } => Ok(Term::arrow(
            taut_expr_to_kernel_term_typed(inner, bvars, var_eq_types)?,
            Term::c("False"),
        )),
        ExprKind::Unary { op, .. } => Err(format!(
            "unsupported unary operator `{:?}` in Layer-3 De Bruijn proof proposition (fail-closed)",
            op
        )),
        ExprKind::Binary { op, left, right } => {
            let l = taut_expr_to_kernel_term_typed(left, bvars, var_eq_types)?;
            let r = taut_expr_to_kernel_term_typed(right, bvars, var_eq_types)?;
            let eq_ty_and_lvl = || -> (Term, Level) {
                for side in [left.as_ref(), right.as_ref()] {
                    if let ExprKind::Ident(v) = &side.kind
                        && let Some((decl_depth, ty_t, eq_lvl)) = var_eq_types.get(v)
                    {
                        let shift = bvars.len().saturating_sub(*decl_depth) as u32;
                        return (ty_t.lift(shift, 0), eq_lvl.clone());
                    }
                }
                (Term::c("Nat"), Level::zero())
            };
            match op {
                BinOp::Add => Ok(Term::apps(Term::c("nat_add"), [l, r])),
                BinOp::Mul => Ok(Term::apps(Term::c("nat_mul"), [l, r])),
                BinOp::Eq => {
                    let (eq_ty, eq_lvl) = eq_ty_and_lvl();
                    Ok(Term::apps(Term::c_levels("Eq", vec![eq_lvl]), [eq_ty, l, r]))
                }
                BinOp::Ne => {
                    let (eq_ty, eq_lvl) = eq_ty_and_lvl();
                    Ok(Term::arrow(
                        Term::apps(Term::c_levels("Eq", vec![eq_lvl]), [eq_ty, l, r]),
                        Term::c("False"),
                    ))
                }
                BinOp::Le => Ok(Term::apps(Term::c("nat_le"), [l, r])),
                BinOp::Lt => Ok(Term::apps(
                    Term::c("nat_le"),
                    [Term::app(Term::c("Nat.succ"), l), r],
                )),
                BinOp::Ge => Ok(Term::apps(Term::c("nat_le"), [r, l])),
                BinOp::Gt => Ok(Term::apps(
                    Term::c("nat_le"),
                    [Term::app(Term::c("Nat.succ"), r), l],
                )),
                BinOp::And => Ok(Term::apps(Term::c("And"), [l, r])),
                BinOp::Or => Ok(Term::apps(Term::c("Or"), [l, r])),
                BinOp::Implies => Ok(Term::arrow(l, r)),
                other => Err(format!(
                    "unsupported binary operator `{:?}` in Layer-3 De Bruijn proof proposition (fail-closed)",
                    other
                )),
            }
        }
        ExprKind::Call { callee, args } => {
            let cname = match &callee.kind {
                ExprKind::Ident(s) => s.as_str(),
                ExprKind::Field { target, field } => {
                    if let ExprKind::Ident(t) = &target.kind {
                        if t == "Nat" && field == "succ" && args.len() == 1 {
                            return Ok(Term::app(
                                Term::c("Nat.succ"),
                                taut_expr_to_kernel_term_typed(&args[0].value, bvars, var_eq_types)?,
                            ));
                        }
                        if t == "Nat" && field == "zero" {
                            return Ok(Term::c("Nat.zero"));
                        }
                    }
                    ""
                }
                _ => "",
            };
            if cname == "succ" && args.len() == 1 {
                return Ok(Term::app(
                    Term::c("Nat.succ"),
                    taut_expr_to_kernel_term_typed(&args[0].value, bvars, var_eq_types)?,
                ));
            }
            if cname == "implies" && args.len() == 2 {
                return Ok(Term::arrow(
                    taut_expr_to_kernel_term_typed(&args[0].value, bvars, var_eq_types)?,
                    taut_expr_to_kernel_term_typed(&args[1].value, bvars, var_eq_types)?,
                ));
            }
            if cname == "eq" && args.len() == 2 {
                return Ok(Term::apps(
                    Term::c_levels("Eq", vec![Level::zero()]),
                    [
                        Term::c("Nat"),
                        taut_expr_to_kernel_term_typed(&args[0].value, bvars, var_eq_types)?,
                        taut_expr_to_kernel_term_typed(&args[1].value, bvars, var_eq_types)?,
                    ],
                ));
            }
            let mut acc = taut_expr_to_kernel_term_typed(callee, bvars, var_eq_types)?;
            for a in args {
                acc = Term::app(acc, taut_expr_to_kernel_term_typed(&a.value, bvars, var_eq_types)?);
            }
            Ok(acc)
        }
        ExprKind::Field { target, field } => {
            if let ExprKind::Ident(t) = &target.kind {
                if t == "Nat" && field == "zero" {
                    return Ok(Term::c("Nat.zero"));
                }
                return Ok(Term::c(format!("{}.{}", t, field)));
            }
            Err(format!(
                "unsupported field access `.{}` in Layer-3 De Bruijn proof proposition (fail-closed)",
                field
            ))
        }
        ExprKind::Quantifier {
            is_forall,
            var,
            var_ty,
            body,
            ..
        } => {
            let vty = match var_ty.as_deref() {
                Some(t) => taut_ty_to_kernel_term(t, bvars)?,
                None => Term::c("Nat"),
            };
            let mut nb = bvars.to_vec();
            nb.push(var.clone());
            let b = taut_expr_to_kernel_term_typed(body, &nb, var_eq_types)?;
            if *is_forall {
                Ok(Term::pi(var.clone(), vty, b))
            } else {
                Ok(Term::apps(
                    Term::c("Exists"),
                    [vty.clone(), Term::lam(var.clone(), vty, b)],
                ))
            }
        }
        other => Err(format!(
            "unsupported expression `{:?}` in Layer-3 De Bruijn proof proposition (fail-closed)",
            std::mem::discriminant(other)
        )),
    }
}

/// Builds the full dependent-kernel theorem type `Π params, req1 -> ... -> ens` for a `proof fn`,
/// supporting universe-polymorphic `Type[u]` binders and user-defined `@proof.inductive` types,
/// then runs the `proof { ... }` tactic steps inside `env`!
pub fn check_proof_fn_tactic_block(
    env: &mut KernelEnv,
    f: &FnDecl,
    steps: &[ProofTacticStep],
) -> ProofScriptResult {
    let fail = |msg: String| ProofScriptResult {
        ok: false,
        theorem_name: f.name.clone(),
        goal_type_pretty: "<untranslatable proposition>".into(),
        proof_term: None,
        initial_goals: Vec::new(),
        remaining_goals: Vec::new(),
        trace: Vec::new(),
        error: Some(msg),
    };
    // 1. Construct theorem goal type: `Π (p1 : T1) ... (pk : Tk), req1 -> ... -> goal`
    let mut bvars: Vec<String> = Vec::new();
    let mut param_tys: Vec<(String, Term)> = Vec::new();
    let mut fn_level_params: Vec<String> = Vec::new();
    let mut var_eq_types: BTreeMap<String, (usize, Term, Level)> = BTreeMap::new();
    let mut sort_of_var: BTreeMap<String, Level> = BTreeMap::new();
    for tp in &f.type_params {
        param_tys.push((tp.clone(), Term::prop()));
        bvars.push(tp.clone());
    }
    for p in &f.params {
        let decl_depth = bvars.len();
        let kty = match taut_ty_to_kernel_term_env(&p.ty, &bvars, Some(env), &mut fn_level_params, None) {
            Ok(t) => t,
            Err(e) => return fail(e),
        };
        if let Term::Sort(l) = &kty {
            // `p : Type u` (Sort (u+1)) => elements of `p` live in `Type u` so `Eq.{u} p a b`!
            if let Level::Succ(inner) = l.normalize() {
                sort_of_var.insert(p.name.clone(), *inner);
            }
        } else {
            let eq_lvl = match &p.ty {
                TypeExpr::Named { name, .. } if sort_of_var.contains_key(name) => {
                    sort_of_var[name].clone()
                }
                _ => {
                    if let Term::Const(_, ls) = kty.split_app().0
                        && let Some(l0) = ls.first()
                    {
                        l0.clone()
                    } else {
                        Level::zero()
                    }
                }
            };
            var_eq_types.insert(p.name.clone(), (decl_depth, kty.clone(), eq_lvl));
        }
        param_tys.push((p.name.clone(), kty));
        bvars.push(p.name.clone());
    }
    let mut goal_body = if !f.ensures.is_empty() {
        let mut iter = f.ensures.iter().rev();
        let mut acc = match taut_expr_to_kernel_term_typed(iter.next().unwrap(), &bvars, &var_eq_types) {
            Ok(t) => t,
            Err(e) => return fail(e),
        };
        for e in iter {
            let et = match taut_expr_to_kernel_term_typed(e, &bvars, &var_eq_types) {
                Ok(t) => t,
                Err(e) => return fail(e),
            };
            acc = Term::apps(Term::c("And"), [et, acc]);
        }
        acc
    } else if let Some(rt) = &f.ret_ty {
        match taut_ty_to_kernel_term_env(rt, &bvars, Some(env), &mut fn_level_params, None) {
            Ok(t) => t,
            Err(e) => return fail(e),
        }
    } else {
        Term::c("True")
    };
    for req in f.requires.iter().rev() {
        let rterm = match taut_expr_to_kernel_term_typed(req, &bvars, &var_eq_types) {
            Ok(t) => t,
            Err(e) => return fail(e),
        };
        goal_body = Term::arrow(rterm, goal_body);
    }
    for (pname, pty) in param_tys.into_iter().rev() {
        goal_body = Term::pi(pname, pty, goal_body);
    }

    let res = run_proof_script(env, &f.name, &goal_body, steps);
    if res.ok {
        if let Some(ref pf) = res.proof_term {
            let _ = env.add_def(DefDecl {
                name: f.name.clone(),
                level_params: fn_level_params,
                ty: goal_body,
                val: pf.clone(),
                is_theorem: true,
            });
        }
    }
    res
}

/// Checks ALL `@proof.inductive` enums and `proof fn`s in a `Program` (in declaration order so
/// later inductives and theorems can cite earlier ones!), returning every item's `ProofScriptResult`.
pub fn evaluate_program_proof_scripts(program: &Program) -> Vec<(String, Span, ProofScriptResult)> {
    let mut env = build_default_proof_kernel_env();
    let mut out = Vec::new();
    for item in &program.items {
        match item {
            Item::Enum(ed) => {
                if let Some(attr) = ed.attrs.iter().find(|a| a.name == "proof.inductive") {
                    let res = register_proof_inductive_enum(&mut env, ed, attr);
                    out.push((ed.name.clone(), ed.span, res));
                }
            }
            Item::Fn(f) => {
                for st in &f.body.stmts {
                    if let Stmt::Ghost {
                        proof_steps: Some(steps),
                        span,
                        ..
                    } = st
                    {
                        let res = check_proof_fn_tactic_block(&mut env, f, steps);
                        out.push((f.name.clone(), *span, res));
                    }
                }
            }
            _ => {}
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn step(t: &str, args: &[&str]) -> ProofTacticStep {
        ProofTacticStep {
            tactic: t.to_string(),
            args: args.iter().map(|s| s.to_string()).collect(),
            span: Span::default(),
        }
    }

    #[test]
    fn lcf_tactic_engine_proves_logic_and_nat_induction_checked_by_kernel() {
        let env = build_default_proof_kernel_env();

        // 1. Propositional logic: `∀ P Q : Prop, (P ∧ Q) → (Q ∧ P)`
        let and_comm_ty = Term::pi(
            "P",
            Term::prop(),
            Term::pi(
                "Q",
                Term::prop(),
                Term::arrow(
                    Term::apps(Term::c("And"), [Term::bvar(1), Term::bvar(0)]),
                    Term::apps(Term::c("And"), [Term::bvar(0), Term::bvar(1)]),
                ),
            ),
        );
        let res1 = run_proof_script(
            &env,
            "and_comm",
            &and_comm_ty,
            &[
                step("intros", &["P", "Q", "h"]),
                step("cases", &["h"]),
                step("split", &[]),
                step("exact", &["hr"]),
                step("exact", &["hl"]),
            ],
        );
        assert!(res1.ok, "and_comm failed: {:?}", res1.error);
        assert!(res1.proof_term.is_some());
        assert_eq!(res1.trace.len(), 5);

        // 2. Disjunction symmetry: `∀ P Q : Prop, (P ∨ Q) → (Q ∨ P)`
        let or_comm_ty = Term::pi(
            "P",
            Term::prop(),
            Term::pi(
                "Q",
                Term::prop(),
                Term::arrow(
                    Term::apps(Term::c("Or"), [Term::bvar(1), Term::bvar(0)]),
                    Term::apps(Term::c("Or"), [Term::bvar(0), Term::bvar(1)]),
                ),
            ),
        );
        let res2 = run_proof_script(
            &env,
            "or_comm",
            &or_comm_ty,
            &[
                step("intros", &["P", "Q", "h"]),
                step("cases", &["h"]),
                step("right", &[]),
                step("assumption", &[]),
                step("left", &[]),
                step("assumption", &[]),
            ],
        );
        assert!(res2.ok, "or_comm failed: {:?}", res2.error);

        // 3. Structural induction + rewrite + refl: `∀ n : Nat, nat_add n 0 = n`!
        let nat = Term::c("Nat");
        let eq0 = Term::c_levels("Eq", vec![Level::zero()]);
        let add_zero_ty = Term::pi(
            "n",
            nat.clone(),
            Term::apps(
                eq0.clone(),
                [
                    nat.clone(),
                    Term::apps(Term::c("nat_add"), [Term::bvar(0), Term::c("Nat.zero")]),
                    Term::bvar(0),
                ],
            ),
        );
        let res3 = run_proof_script(
            &env,
            "nat_add_zero",
            &add_zero_ty,
            &[
                step("intro", &["n"]),
                step("induction", &["n"]),
                step("refl", &[]),
                step("rewrite", &["ih"]),
                step("refl", &[]),
            ],
        );
        assert!(res3.ok, "nat_add_zero induction failed: {:?}", res3.error);
        // Check trace captured live subgoals after `induction n` (2 open subgoals!)
        assert_eq!(res3.trace[1].goals_after.len(), 2);

        // 4. `omega` discharges `∀ n : Nat, nat_add n 0 = n` automatically in 2 lines!
        let res4 = run_proof_script(
            &env,
            "nat_add_zero_omega",
            &add_zero_ty,
            &[step("intro", &["n"]), step("omega", &[])],
        );
        assert!(res4.ok, "omega failed: {:?}", res4.error);

        // 5. Negative: incomplete proof MUST fail closed with open goal reported!
        let res_bad = run_proof_script(&env, "incomplete", &add_zero_ty, &[step("intro", &["n"])]);
        assert!(!res_bad.ok);
        assert_eq!(res_bad.remaining_goals.len(), 1);
    }
}
