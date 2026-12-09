//! MIR Verifier Milestone 4–5 Extension (`verify_program_via_mir_m5`).
//!
//! Extends the MIR CFG verifier (`taut_mir::lower_program_to_mir` + `verify_mir_fn`) with
//! strictly Fail-Closed Z3 SMT verification over:
//! 1. Arbitrarily nested records and record `where` invariants (assumed on params, proved on construction)
//! 2. Algebraic `enum` ADTs (`AllocEnum`, `EnumTagEq`, `EnumFieldLoad`) and tag-discriminated `match`
//! 3. `List[T]` length tracking (`len(xs) >= 0`) and mandatory bounds-safe indexing (`0 <= idx < len(xs)`)
//! 4. Exact IEEE-754 `Float`/`Float64` (`(_ FloatingPoint 11 53)`) and `Float32` (`(_ FloatingPoint 8 24)`)
//!    arithmetic with Fail-Closed `is_finite`/`NaN`/`Inf` enforcement
//! 5. Self-recursive `pure fn` with well-founded `@verify.decreases(measure)` termination + inductive `ensures`
//! 6. `inout` parameters with `old(...)` pre-state snapshots in `ensures`

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use taut_mir::{
    BlockId, MirFunction, MirInst, MirLoopInfo, MirProgram, MirTerminator, MirVal,
    lower_program_to_mir, verify::terminator_edges, verify_mir_fn,
};
use taut_syntax::*;

use crate::mir_verify::{
    I64_MAX_SMT, I64_MIN_SMT, MirFnVerifyResult, MirVerifyOutcome, MirVerifyReport,
    conjoin_cond, encode_cast_int_smt, encode_wrap64_add, encode_wrap64_neg,
    encode_wrap64_sub,
};

fn implies_cond(rc: &str, formula: &str) -> String {
    if rc == "true" {
        formula.to_string()
    } else {
        format!("(=> {} {})", rc, formula)
    }
}
use crate::smt::{SmtOutcome, SmtSort, encode_smt_tdiv, encode_smt_tmod, smt_ident, solve_raw_smtlib};

#[derive(Debug, Clone, PartialEq, Eq)]
enum M5Shape {
    Int { bits: u8, signed: bool },
    Bool,
    Float64,
    Float32,
    Record {
        name: String,
        fields: BTreeMap<String, M5Shape>,
    },
    Enum {
        name: String,
        variants: Vec<(String, Vec<M5Shape>)>,
    },
    Tuple(Vec<M5Shape>),
    List {
        elem: Box<M5Shape>,
    },
}

impl M5Shape {
    fn smt_scalar_sort(&self) -> Option<(&'static str, SmtSort)> {
        match self {
            M5Shape::Int { .. } => Some(("Int", SmtSort::Int)),
            M5Shape::Bool => Some(("Bool", SmtSort::Bool)),
            M5Shape::Float64 => Some(("(_ FloatingPoint 11 53)", SmtSort::Float64)),
            M5Shape::Float32 => Some(("(_ FloatingPoint 8 24)", SmtSort::Float32)),
            _ => None,
        }
    }

    fn is_flat_scalar_record(&self) -> bool {
        match self {
            M5Shape::Record { fields, .. } => {
                !fields.is_empty() && fields.values().all(|f| f.smt_scalar_sort().is_some())
            }
            _ => false,
        }
    }

    fn int_bounds_smt(&self) -> Option<(&'static str, &'static str)> {
        match self {
            M5Shape::Int { bits: 64, signed: true } => Some((I64_MIN_SMT, I64_MAX_SMT)),
            M5Shape::Int { bits: 64, signed: false } => Some(("0", "18446744073709551615")),
            M5Shape::Int { bits: 32, signed: true } => Some(("(- 2147483648)", "2147483647")),
            M5Shape::Int { bits: 32, signed: false } => Some(("0", "4294967295")),
            M5Shape::Int { bits: 16, signed: true } => Some(("(- 32768)", "32767")),
            M5Shape::Int { bits: 16, signed: false } => Some(("0", "65535")),
            M5Shape::Int { bits: 8, signed: true } => Some(("(- 128)", "127")),
            M5Shape::Int { bits: 8, signed: false } => Some(("0", "255")),
            _ => None,
        }
    }
}

#[derive(Debug, Clone)]
enum M5ListStorage {
    Scalar(String),
    RecordFields {
        record_name: String,
        field_arrs: BTreeMap<String, (M5Shape, String)>,
    },
}

#[derive(Debug, Clone)]
enum M5Sym {
    Int { term: String, bits: u8, signed: bool },
    Bool(String),
    Float { term: String, is_f32: bool },
    Record {
        name: String,
        fields: BTreeMap<String, M5Sym>,
    },
    Enum {
        name: String,
        tag: String,
        /// Per-variant payload symbolic values indexed by variant index.
        variants: Vec<(String, Vec<M5Sym>)>,
    },
    Tuple(Vec<M5Sym>),
    List {
        elem_shape: M5Shape,
        len: String,
        storage: M5ListStorage,
    },
}

impl M5Sym {
    fn shape(&self) -> M5Shape {
        match self {
            M5Sym::Int { bits, signed, .. } => M5Shape::Int {
                bits: *bits,
                signed: *signed,
            },
            M5Sym::Bool(_) => M5Shape::Bool,
            M5Sym::Float { is_f32: true, .. } => M5Shape::Float32,
            M5Sym::Float { is_f32: false, .. } => M5Shape::Float64,
            M5Sym::Record { name, fields } => M5Shape::Record {
                name: name.clone(),
                fields: fields.iter().map(|(k, v)| (k.clone(), v.shape())).collect(),
            },
            M5Sym::Enum { name, variants, .. } => M5Shape::Enum {
                name: name.clone(),
                variants: variants
                    .iter()
                    .map(|(vn, ps)| (vn.clone(), ps.iter().map(|p| p.shape()).collect()))
                    .collect(),
            },
            M5Sym::Tuple(es) => M5Shape::Tuple(es.iter().map(|e| e.shape()).collect()),
            M5Sym::List { elem_shape, .. } => M5Shape::List {
                elem: Box::new(elem_shape.clone()),
            },
        }
    }

    fn as_int(&self) -> Result<&str, String> {
        match self {
            M5Sym::Int { term, .. } => Ok(term.as_str()),
            other => Err(format!("expected Int symbolic value, got {:?}", other.shape())),
        }
    }

    fn as_bool(&self) -> Result<&str, String> {
        match self {
            M5Sym::Bool(t) => Ok(t.as_str()),
            other => Err(format!("expected Bool symbolic value, got {:?}", other.shape())),
        }
    }
}

pub(super) struct M5Ctx<'a> {
    pub(super) decl_map: &'a BTreeMap<String, &'a FnDecl>,
    pub(super) type_aliases: &'a BTreeMap<String, &'a TypeAliasDecl>,
    pub(super) records: &'a BTreeMap<String, &'a RecordDecl>,
    pub(super) enums: &'a BTreeMap<String, &'a EnumDecl>,
    pub(super) consts: &'a BTreeMap<String, &'a ConstDecl>,
}

struct M5SmtBuilder {
    decls: Vec<String>,
    vars: BTreeMap<String, SmtSort>,
    assertions: Vec<String>,
    next_id: usize,
    uses_fp: bool,
    uses_array: bool,
    uses_bv: bool,
    /// Maps an `Int` SSA term produced by a BV64 op back to its underlying `(_ BitVec 64)` symbol
    /// so chained bitwise ops stay in pure BV64 without redundant `int2bv(bv2nat(...))` round-trips.
    bv_terms: BTreeMap<String, String>,
}

impl M5SmtBuilder {
    fn new() -> Self {
        Self {
            decls: Vec::new(),
            vars: BTreeMap::new(),
            assertions: Vec::new(),
            next_id: 0,
            uses_fp: false,
            uses_array: false,
            uses_bv: false,
            bv_terms: BTreeMap::new(),
        }
    }

    fn bv64_of(&self, int_term: &str) -> String {
        if let Some(bv) = self.bv_terms.get(int_term) {
            return bv.clone();
        }
        if let Some(k) = parse_smt_int_literal(int_term) {
            return format!("#x{:016x}", k as u64);
        }
        format!("((_ int2bv 64) {})", int_term)
    }

    fn fresh(&mut self, prefix: &str) -> String {
        let id = self.next_id;
        self.next_id += 1;
        format!("__m5_{}_{}", prefix, id)
    }

    fn decl_const(&mut self, name: String, smt_ty: &str, sort: Option<SmtSort>) -> String {
        self.decls.push(format!("(declare-const {} {})", name, smt_ty));
        if let Some(s) = sort {
            self.vars.insert(name.clone(), s);
        }
        name
    }

    fn assert_formula(&mut self, f: String) {
        self.assertions.push(f);
    }

    fn declare_shape(&mut self, prefix: &str, shape: &M5Shape, record_in_vars: bool) -> Result<M5Sym, String> {
        match shape {
            M5Shape::Int { bits, signed } => {
                let sym = self.decl_const(
                    prefix.to_string(),
                    "Int",
                    if record_in_vars { Some(SmtSort::Int) } else { None },
                );
                if let Some((lo, hi)) = shape.int_bounds_smt() {
                    self.assert_formula(format!("(and (<= {} {}) (<= {} {}))", lo, sym, sym, hi));
                }
                Ok(M5Sym::Int {
                    term: sym,
                    bits: *bits,
                    signed: *signed,
                })
            }
            M5Shape::Bool => {
                let sym = self.decl_const(
                    prefix.to_string(),
                    "Bool",
                    if record_in_vars { Some(SmtSort::Bool) } else { None },
                );
                Ok(M5Sym::Bool(sym))
            }
            M5Shape::Float64 => {
                self.uses_fp = true;
                let sym = self.decl_const(
                    prefix.to_string(),
                    "(_ FloatingPoint 11 53)",
                    if record_in_vars { Some(SmtSort::Float64) } else { None },
                );
                Ok(M5Sym::Float {
                    term: sym,
                    is_f32: false,
                })
            }
            M5Shape::Float32 => {
                self.uses_fp = true;
                let sym = self.decl_const(
                    prefix.to_string(),
                    "(_ FloatingPoint 8 24)",
                    if record_in_vars { Some(SmtSort::Float32) } else { None },
                );
                Ok(M5Sym::Float {
                    term: sym,
                    is_f32: true,
                })
            }
            M5Shape::Record { name, fields } => {
                let mut fsyms = BTreeMap::new();
                for (fname, fshape) in fields {
                    let fp = format!("{}__fld__{}", prefix, fname);
                    fsyms.insert(fname.clone(), self.declare_shape(&fp, fshape, record_in_vars)?);
                }
                Ok(M5Sym::Record {
                    name: name.clone(),
                    fields: fsyms,
                })
            }
            M5Shape::Enum { name, variants } => {
                let tag = self.decl_const(
                    format!("{}__tag", prefix),
                    "Int",
                    if record_in_vars { Some(SmtSort::Int) } else { None },
                );
                self.assert_formula(format!(
                    "(and (<= 0 {}) (< {} {}))",
                    tag,
                    tag,
                    variants.len()
                ));
                let mut vsyms = Vec::with_capacity(variants.len());
                for (vidx, (vname, pshapes)) in variants.iter().enumerate() {
                    let mut psyms = Vec::with_capacity(pshapes.len());
                    for (pidx, ps) in pshapes.iter().enumerate() {
                        let pp = format!("{}__v{}_p{}", prefix, vidx, pidx);
                        psyms.push(self.declare_shape(&pp, ps, record_in_vars)?);
                    }
                    vsyms.push((vname.clone(), psyms));
                }
                Ok(M5Sym::Enum {
                    name: name.clone(),
                    tag,
                    variants: vsyms,
                })
            }
            M5Shape::Tuple(es) => {
                let mut psyms = Vec::with_capacity(es.len());
                for (i, esh) in es.iter().enumerate() {
                    let tp = format!("{}__t{}", prefix, i);
                    psyms.push(self.declare_shape(&tp, esh, record_in_vars)?);
                }
                Ok(M5Sym::Tuple(psyms))
            }
            M5Shape::List { elem } => {
                self.uses_array = true;
                let len = self.decl_const(
                    format!("{}__len", prefix),
                    "Int",
                    if record_in_vars { Some(SmtSort::Int) } else { None },
                );
                self.assert_formula(format!("(and (<= 0 {}) (<= {} {}))", len, len, I64_MAX_SMT));
                if let Some((esmt, _)) = elem.smt_scalar_sort() {
                    if matches!(**elem, M5Shape::Float64 | M5Shape::Float32) {
                        self.uses_fp = true;
                    }
                    let arr = self.decl_const(
                        format!("{}__arr", prefix),
                        &format!("(Array Int {})", esmt),
                        None,
                    );
                    Ok(M5Sym::List {
                        elem_shape: (**elem).clone(),
                        len,
                        storage: M5ListStorage::Scalar(arr),
                    })
                } else if let M5Shape::Record { name, fields } = &**elem
                    && elem.is_flat_scalar_record()
                {
                    let mut field_arrs = BTreeMap::new();
                    for (fname, fshape) in fields {
                        let (fsmt, _) = fshape.smt_scalar_sort().unwrap();
                        if matches!(fshape, M5Shape::Float64 | M5Shape::Float32) {
                            self.uses_fp = true;
                        }
                        let farr = self.decl_const(
                            format!("{}__arr_{}", prefix, fname),
                            &format!("(Array Int {})", fsmt),
                            None,
                        );
                        field_arrs.insert(fname.clone(), (fshape.clone(), farr));
                    }
                    Ok(M5Sym::List {
                        elem_shape: (**elem).clone(),
                        len,
                        storage: M5ListStorage::RecordFields {
                            record_name: name.clone(),
                            field_arrs,
                        },
                    })
                } else {
                    Err("nested non-scalar List elements (beyond List[Record]) not yet supported in M5 MIR verifier".into())
                }
            }
        }
    }

    fn bind_fresh(&mut self, prefix: &str, smt_ty: &str, expr: String) -> String {
        let name = self.fresh(prefix);
        self.decl_const(name.clone(), smt_ty, None);
        self.assert_formula(format!("(= {} {})", name, expr));
        name
    }

    fn merge_sym(&mut self, cond: &str, t: &M5Sym, e: &M5Sym) -> Result<M5Sym, String> {
        match (t, e) {
            (
                M5Sym::Int {
                    term: lt,
                    bits,
                    signed,
                },
                M5Sym::Int { term: rt, .. },
            ) => {
                if lt == rt {
                    return Ok(M5Sym::Int {
                        term: lt.clone(),
                        bits: *bits,
                        signed: *signed,
                    });
                }
                let term = self.bind_fresh("phi", "Int", format!("(ite {} {} {})", cond, lt, rt));
                Ok(M5Sym::Int {
                    term,
                    bits: *bits,
                    signed: *signed,
                })
            }
            (M5Sym::Bool(lt), M5Sym::Bool(rt)) => {
                if lt == rt {
                    return Ok(M5Sym::Bool(lt.clone()));
                }
                let term = self.bind_fresh("phi", "Bool", format!("(ite {} {} {})", cond, lt, rt));
                Ok(M5Sym::Bool(term))
            }
            (
                M5Sym::Float {
                    term: lt,
                    is_f32: lf,
                },
                M5Sym::Float {
                    term: rt,
                    is_f32: rf,
                },
            ) if lf == rf => {
                if lt == rt {
                    return Ok(M5Sym::Float {
                        term: lt.clone(),
                        is_f32: *lf,
                    });
                }
                let smt_ty = if *lf {
                    "(_ FloatingPoint 8 24)"
                } else {
                    "(_ FloatingPoint 11 53)"
                };
                let term = self.bind_fresh("phi", smt_ty, format!("(ite {} {} {})", cond, lt, rt));
                Ok(M5Sym::Float { term, is_f32: *lf })
            }
            (
                M5Sym::Record {
                    name: ln,
                    fields: lf,
                },
                M5Sym::Record {
                    name: rn,
                    fields: rf,
                },
            ) if ln == rn => {
                let mut merged = BTreeMap::new();
                for (k, lv) in lf {
                    let rv = rf
                        .get(k)
                        .ok_or_else(|| format!("missing record field `{}` in branch merge", k))?;
                    merged.insert(k.clone(), self.merge_sym(cond, lv, rv)?);
                }
                Ok(M5Sym::Record {
                    name: ln.clone(),
                    fields: merged,
                })
            }
            (
                M5Sym::Enum {
                    name: ln,
                    tag: lt,
                    variants: lvs,
                },
                M5Sym::Enum {
                    name: rn,
                    tag: rt,
                    variants: rvs,
                },
            ) if ln == rn && lvs.len() == rvs.len() => {
                let mut merged_vs = Vec::with_capacity(lvs.len());
                for ((vn, lps), (_, rps)) in lvs.iter().zip(rvs.iter()) {
                    let mut mps = Vec::with_capacity(lps.len());
                    for (lp, rp) in lps.iter().zip(rps.iter()) {
                        mps.push(self.merge_sym(cond, lp, rp)?);
                    }
                    merged_vs.push((vn.clone(), mps));
                }
                let tag = if lt == rt {
                    lt.clone()
                } else {
                    self.bind_fresh("etag", "Int", format!("(ite {} {} {})", cond, lt, rt))
                };
                Ok(M5Sym::Enum {
                    name: ln.clone(),
                    tag,
                    variants: merged_vs,
                })
            }
            (M5Sym::Tuple(lt), M5Sym::Tuple(rt)) if lt.len() == rt.len() => {
                let mut merged = Vec::with_capacity(lt.len());
                for (a, b) in lt.iter().zip(rt.iter()) {
                    merged.push(self.merge_sym(cond, a, b)?);
                }
                Ok(M5Sym::Tuple(merged))
            }
            (
                M5Sym::List {
                    elem_shape: le,
                    len: ll,
                    storage: ls,
                },
                M5Sym::List {
                    elem_shape: re,
                    len: rl,
                    storage: rs,
                },
            ) if le == re => {
                let len = if ll == rl {
                    ll.clone()
                } else {
                    self.bind_fresh("llen", "Int", format!("(ite {} {} {})", cond, ll, rl))
                };
                let storage = match (ls, rs) {
                    (M5ListStorage::Scalar(la), M5ListStorage::Scalar(ra)) => {
                        let arr = if la == ra {
                            la.clone()
                        } else {
                            let esmt = le.smt_scalar_sort().map(|(s, _)| s).unwrap_or("Int");
                            self.bind_fresh(
                                "larr",
                                &format!("(Array Int {})", esmt),
                                format!("(ite {} {} {})", cond, la, ra),
                            )
                        };
                        M5ListStorage::Scalar(arr)
                    }
                    (
                        M5ListStorage::RecordFields {
                            record_name: ln,
                            field_arrs: lf,
                        },
                        M5ListStorage::RecordFields {
                            record_name: rn,
                            field_arrs: rf,
                        },
                    ) if ln == rn => {
                        let mut merged = BTreeMap::new();
                        for (fname, (fsh, la)) in lf {
                            let (_, ra) = rf
                                .get(fname)
                                .ok_or_else(|| format!("missing List[Record] field `{}` in merge", fname))?;
                            let arr = if la == ra {
                                la.clone()
                            } else {
                                let fsmt = fsh.smt_scalar_sort().map(|(s, _)| s).unwrap_or("Int");
                                self.bind_fresh(
                                    "larr",
                                    &format!("(Array Int {})", fsmt),
                                    format!("(ite {} {} {})", cond, la, ra),
                                )
                            };
                            merged.insert(fname.clone(), (fsh.clone(), arr));
                        }
                        M5ListStorage::RecordFields {
                            record_name: ln.clone(),
                            field_arrs: merged,
                        }
                    }
                    _ => return Err("incompatible List storage shapes in branch merge".into()),
                };
                Ok(M5Sym::List {
                    elem_shape: le.clone(),
                    len,
                    storage,
                })
            }
            _ => Err(format!(
                "incompatible branch merge shapes {:?} vs {:?}",
                t.shape(),
                e.shape()
            )),
        }
    }

    fn check_obligation(&self, obligation: &str) -> SmtOutcome {
        let mut script = String::with_capacity(2048);
        let logic = if self.uses_bv {
            "ALL"
        } else {
            match (self.uses_fp, self.uses_array) {
                (true, true) => "ALL",
                (true, false) => "QF_FP",
                (false, true) => "QF_AUFLIA",
                (false, false) => "QF_NIA",
            }
        };
        script.push_str(&format!("(set-logic {})\n", logic));
        script.push_str("(set-option :rlimit 4000000)\n");
        for d in &self.decls {
            script.push_str(d);
            script.push('\n');
        }
        for a in &self.assertions {
            script.push_str("(assert ");
            script.push_str(a);
            script.push_str(")\n");
        }
        script.push_str("(assert (not ");
        script.push_str(obligation);
        script.push_str("))\n");
        script.push_str("(check-sat)\n");
        script.push_str("(get-model)\n");
        solve_raw_smtlib(&script, &self.vars)
    }
}

fn format_fp_const(x: f64, is_f32: bool) -> Result<String, String> {
    if is_f32 {
        let bits = (x as f32).to_bits();
        Ok(format!("((_ to_fp 8 24) #x{:08x})", bits))
    } else {
        let bits = x.to_bits();
        Ok(format!("((_ to_fp 11 53) #x{:016x})", bits))
    }
}

fn resolve_m5_type(
    ty: &TypeExpr,
    ctx: &M5Ctx<'_>,
    depth: usize,
) -> Result<(M5Shape, Vec<Expr>), String> {
    if depth > 12 {
        return Err(format!("recursive/cyclic type `{}` exceeds M5 depth", ty.display_name()));
    }
    match ty {
        TypeExpr::Named { name, args, .. } => match name.as_str() {
            "Int" | "Int64" | "ISize" if args.is_empty() => {
                Ok((M5Shape::Int { bits: 64, signed: true }, Vec::new()))
            }
            "UInt64" | "USize" if args.is_empty() => {
                Ok((M5Shape::Int { bits: 64, signed: false }, Vec::new()))
            }
            "Int32" | "CInt" if args.is_empty() => {
                Ok((M5Shape::Int { bits: 32, signed: true }, Vec::new()))
            }
            "UInt32" | "CUInt" if args.is_empty() => {
                Ok((M5Shape::Int { bits: 32, signed: false }, Vec::new()))
            }
            "Int16" if args.is_empty() => {
                Ok((M5Shape::Int { bits: 16, signed: true }, Vec::new()))
            }
            "UInt16" if args.is_empty() => {
                Ok((M5Shape::Int { bits: 16, signed: false }, Vec::new()))
            }
            "Int8" if args.is_empty() => Ok((M5Shape::Int { bits: 8, signed: true }, Vec::new())),
            "UInt8" | "Byte" if args.is_empty() => {
                Ok((M5Shape::Int { bits: 8, signed: false }, Vec::new()))
            }
            "Bool" if args.is_empty() => Ok((M5Shape::Bool, Vec::new())),
            "Float" | "Float64" if args.is_empty() => Ok((M5Shape::Float64, Vec::new())),
            "Float32" if args.is_empty() => Ok((M5Shape::Float32, Vec::new())),
            "List" if args.len() == 1 => {
                let (eshape, _) = resolve_m5_type(&args[0], ctx, depth + 1)?;
                if eshape.smt_scalar_sort().is_none() && !eshape.is_flat_scalar_record() {
                    return Err(format!(
                        "List element type `{}` not scalar or flat scalar Record in M5 MIR verifier",
                        args[0].display_name()
                    ));
                }
                Ok((M5Shape::List { elem: Box::new(eshape) }, Vec::new()))
            }
            "Option" if args.len() == 1 => {
                let (tshape, _) = resolve_m5_type(&args[0], ctx, depth + 1)?;
                Ok((
                    M5Shape::Enum {
                        name: "Option".into(),
                        variants: vec![("Some".into(), vec![tshape]), ("None".into(), Vec::new())],
                    },
                    Vec::new(),
                ))
            }
            "Result" if args.len() == 2 => {
                let (oshape, _) = resolve_m5_type(&args[0], ctx, depth + 1)?;
                let (eshape, _) = resolve_m5_type(&args[1], ctx, depth + 1)?;
                Ok((
                    M5Shape::Enum {
                        name: "Result".into(),
                        variants: vec![("Ok".into(), vec![oshape]), ("Err".into(), vec![eshape])],
                    },
                    Vec::new(),
                ))
            }
            other => {
                if let Some(ta) = ctx.type_aliases.get(other)
                    && args.is_empty()
                {
                    if !ta.type_params.is_empty() || ta.variadic_param.is_some() {
                        return Err(format!("parameterized alias `{}` unsupported in M5", other));
                    }
                    let (base_shape, mut preds) = resolve_m5_type(&ta.base, ctx, depth + 1)?;
                    if let Some(p) = &ta.predicate {
                        preds.push(p.clone());
                    }
                    Ok((base_shape, preds))
                } else if let Some(rdecl) = ctx.records.get(other) {
                    if rdecl.type_params.len() != args.len() {
                        return Err(format!(
                            "generic record `{}` expects {} type args, got {}",
                            other,
                            rdecl.type_params.len(),
                            args.len()
                        ));
                    }
                    let tmap: BTreeMap<String, TypeExpr> = rdecl
                        .type_params
                        .iter()
                        .cloned()
                        .zip(args.iter().cloned())
                        .collect();
                    let mut fields = BTreeMap::new();
                    for f in &rdecl.fields {
                        let fty = subst_m5_type_expr(&f.ty, &tmap);
                        let (fs, _) = resolve_m5_type(&fty, ctx, depth + 1)?;
                        fields.insert(f.name.clone(), fs);
                    }
                    Ok((
                        M5Shape::Record {
                            name: rdecl.name.clone(),
                            fields,
                        },
                        Vec::new(),
                    ))
                } else if let Some(edecl) = ctx.enums.get(other) {
                    if edecl.type_params.len() != args.len() {
                        return Err(format!(
                            "generic enum `{}` expects {} type args, got {}",
                            other,
                            edecl.type_params.len(),
                            args.len()
                        ));
                    }
                    let tmap: BTreeMap<String, TypeExpr> = edecl
                        .type_params
                        .iter()
                        .cloned()
                        .zip(args.iter().cloned())
                        .collect();
                    let mut variants = Vec::with_capacity(edecl.variants.len());
                    for v in &edecl.variants {
                        let mut psyms = Vec::with_capacity(v.fields.len());
                        for pty in &v.fields {
                            let ity = subst_m5_type_expr(&pty.ty, &tmap);
                            let (ps, _) = resolve_m5_type(&ity, ctx, depth + 1)?;
                            psyms.push(ps);
                        }
                        variants.push((v.name.clone(), psyms));
                    }
                    Ok((
                        M5Shape::Enum {
                            name: edecl.name.clone(),
                            variants,
                        },
                        Vec::new(),
                    ))
                } else {
                    Err(format!("unknown type `{}` in M5 MIR verifier", other))
                }
            }
        },
        TypeExpr::Tuple(elems, _) if !elems.is_empty() => {
            let mut shapes = Vec::with_capacity(elems.len());
            for el in elems {
                let (sh, _) = resolve_m5_type(el, ctx, depth + 1)?;
                shapes.push(sh);
            }
            Ok((M5Shape::Tuple(shapes), Vec::new()))
        }
        TypeExpr::Array { elem, .. } => {
            let (eshape, _) = resolve_m5_type(elem, ctx, depth + 1)?;
            if eshape.smt_scalar_sort().is_none() && !eshape.is_flat_scalar_record() {
                return Err(format!(
                    "Array element type `{}` not scalar or flat scalar Record in M5 MIR verifier",
                    elem.display_name()
                ));
            }
            Ok((M5Shape::List { elem: Box::new(eshape) }, Vec::new()))
        }
        _ => Err(format!("unsupported type `{}` in M5 MIR verifier", ty.display_name())),
    }
}

fn subst_m5_type_expr(ty: &TypeExpr, tmap: &BTreeMap<String, TypeExpr>) -> TypeExpr {
    if tmap.is_empty() {
        return ty.clone();
    }
    match ty {
        TypeExpr::Named {
            name,
            version,
            args,
            span,
        } => {
            if args.is_empty()
                && let Some(rep) = tmap.get(name)
            {
                return rep.clone();
            }
            TypeExpr::Named {
                name: name.clone(),
                version: version.clone(),
                args: args.iter().map(|a| subst_m5_type_expr(a, tmap)).collect(),
                span: *span,
            }
        }
        TypeExpr::Tuple(es, sp) => TypeExpr::Tuple(
            es.iter().map(|e| subst_m5_type_expr(e, tmap)).collect(),
            *sp,
        ),
        TypeExpr::Array { elem, len, span } => TypeExpr::Array {
            elem: Box::new(subst_m5_type_expr(elem, tmap)),
            len: *len,
            span: *span,
        },
        other => other.clone(),
    }
}

fn extract_decreases_attr(f: &FnDecl) -> Option<Expr> {
    for a in &f.attrs {
        if (a.name == "verify.decreases" || a.name == "decreases") && a.args.len() == 1 {
            return Some(a.args[0].value.clone());
        }
    }
    None
}

fn encode_m5_contract(
    expr: &Expr,
    env: &BTreeMap<String, M5Sym>,
    old_env: Option<&BTreeMap<String, M5Sym>>,
    self_val: Option<&M5Sym>,
    ctx: &M5Ctx<'_>,
    b: &mut M5SmtBuilder,
) -> Result<M5Sym, String> {
    match &expr.kind {
        ExprKind::Int(n) => Ok(M5Sym::Int {
            term: if *n < 0 {
                format!("(- {})", n.unsigned_abs())
            } else {
                n.to_string()
            },
            bits: 64,
            signed: true,
        }),
        ExprKind::UnitValue { value, unit } => {
            let n = taut_syntax::unit_value_scaled(*value, unit);
            Ok(M5Sym::Int {
                term: if n < 0 {
                    format!("(- {})", n.unsigned_abs())
                } else {
                    n.to_string()
                },
                bits: 64,
                signed: true,
            })
        }
        ExprKind::Bool(v) => Ok(M5Sym::Bool(if *v { "true" } else { "false" }.into())),
        ExprKind::Float(x) => {
            b.uses_fp = true;
            Ok(M5Sym::Float {
                term: format_fp_const(*x, false)?,
                is_f32: false,
            })
        }
        ExprKind::Ident(name) => {
            if name == "self" {
                if let Some(sv) = self_val {
                    return Ok(sv.clone());
                }
            }
            if let Some(v) = env.get(name) {
                return Ok(v.clone());
            }
            if let Some(c) = ctx.consts.get(name) {
                return encode_m5_contract(&c.value, &BTreeMap::new(), None, None, ctx, b);
            }
            Err(format!("unresolved contract identifier `{}`", name))
        }
        ExprKind::Field { target, field } => {
            let tv = encode_m5_contract(target, env, old_env, self_val, ctx, b)?;
            match tv {
                M5Sym::Record { fields, name } => fields
                    .get(field)
                    .cloned()
                    .ok_or_else(|| format!("unknown field `{}.{}` in contract", name, field)),
                other => Err(format!(
                    "field `.{}` on non-record `{:?}` in contract",
                    field,
                    other.shape()
                )),
            }
        }
        ExprKind::TupleIndex { target, index } => {
            let tv = encode_m5_contract(target, env, old_env, self_val, ctx, b)?;
            match tv {
                M5Sym::Tuple(es) => es
                    .get(*index)
                    .cloned()
                    .ok_or_else(|| format!("tuple index .{} out of range in contract", index)),
                other => Err(format!("tuple index .{} on non-tuple `{:?}` in contract", index, other.shape())),
            }
        }
        ExprKind::Index { target, index } => {
            let tv = encode_m5_contract(target, env, old_env, self_val, ctx, b)?;
            let iv = encode_m5_contract(index, env, old_env, self_val, ctx, b)?;
            let idx_t = iv.as_int()?;
            match tv {
                M5Sym::List { elem_shape, storage, .. } => match storage {
                    M5ListStorage::Scalar(arr) => {
                        let sel = format!("(select {} {})", arr, idx_t);
                        Ok(wrap_scalar_term(sel, &elem_shape))
                    }
                    M5ListStorage::RecordFields {
                        record_name,
                        field_arrs,
                    } => {
                        let mut fields = BTreeMap::new();
                        for (fname, (fsh, farr)) in field_arrs {
                            let sel = format!("(select {} {})", farr, idx_t);
                            fields.insert(fname, wrap_scalar_term(sel, &fsh));
                        }
                        Ok(M5Sym::Record {
                            name: record_name,
                            fields,
                        })
                    }
                },
                other => Err(format!("indexing non-list `{:?}` in contract", other.shape())),
            }
        }
        ExprKind::Old(inner) => {
            let oenv = old_env.ok_or("`old(...)` only valid inside `ensures`")?;
            encode_m5_contract(inner, oenv, None, None, ctx, b)
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::Ident(cname) = &callee.kind {
                if cname == "old" && args.len() == 1 {
                    let oenv = old_env.ok_or("`old(...)` only valid inside `ensures`")?;
                    return encode_m5_contract(&args[0].value, oenv, None, None, ctx, b);
                }
                if cname == "len" && args.len() == 1 {
                    let lv = encode_m5_contract(&args[0].value, env, old_env, self_val, ctx, b)?;
                    if let M5Sym::List { len, .. } = lv {
                        return Ok(M5Sym::Int {
                            term: len,
                            bits: 64,
                            signed: true,
                        });
                    }
                    return Err("`len(...)` requires List argument in M5 contract".into());
                }
                if cname == "is_finite" && args.len() == 1 {
                    let fv = encode_m5_contract(&args[0].value, env, old_env, self_val, ctx, b)?;
                    if let M5Sym::Float { term, .. } = fv {
                        b.uses_fp = true;
                        return Ok(M5Sym::Bool(format!(
                            "(not (or (fp.isNaN {}) (fp.isInfinite {})))",
                            term, term
                        )));
                    }
                    return Err("`is_finite(...)` requires Float argument".into());
                }
                if cname == "is_nan" && args.len() == 1 {
                    let fv = encode_m5_contract(&args[0].value, env, old_env, self_val, ctx, b)?;
                    if let M5Sym::Float { term, .. } = fv {
                        b.uses_fp = true;
                        return Ok(M5Sym::Bool(format!("(fp.isNaN {})", term)));
                    }
                    return Err("`is_nan(...)` requires Float argument".into());
                }
            }
            if let ExprKind::Field { target, field } = &callee.kind
                && matches!(field.as_str(), "len" | "byte_len")
                && args.is_empty()
            {
                let lv = encode_m5_contract(target, env, old_env, self_val, ctx, b)?;
                if let M5Sym::List { len, .. } = lv {
                    return Ok(M5Sym::Int {
                        term: len,
                        bits: 64,
                        signed: true,
                    });
                }
                return Err("`.len()` requires List argument in M5 contract".into());
            }
            Err("unsupported call in M5 contract expression".into())
        }
        ExprKind::Cast { expr: inner, ty } => {
            let iv = encode_m5_contract(inner, env, old_env, self_val, ctx, b)?;
            let tname = ty.display_name();
            match tname.as_str() {
                "Float32" => {
                    b.uses_fp = true;
                    match iv {
                        M5Sym::Float { is_f32: true, .. } => Ok(iv),
                        M5Sym::Float { term, is_f32: false } => Ok(M5Sym::Float {
                            term: format!("((_ to_fp 8 24) RNE {})", term),
                            is_f32: true,
                        }),
                        M5Sym::Int { term, .. } => Ok(M5Sym::Float {
                            term: format!("((_ to_fp 8 24) RNE (to_real {}))", term),
                            is_f32: true,
                        }),
                        _ => Err("unsupported cast to Float32 in M5 contract".into()),
                    }
                }
                "Float" | "Float64" => {
                    b.uses_fp = true;
                    match iv {
                        M5Sym::Float { is_f32: false, .. } => Ok(iv),
                        M5Sym::Float { term, is_f32: true } => Ok(M5Sym::Float {
                            term: format!("((_ to_fp 11 53) RNE {})", term),
                            is_f32: false,
                        }),
                        M5Sym::Int { term, .. } => Ok(M5Sym::Float {
                            term: format!("((_ to_fp 11 53) RNE (to_real {}))", term),
                            is_f32: false,
                        }),
                        _ => Err("unsupported cast to Float64 in M5 contract".into()),
                    }
                }
                _ => {
                    if let (Ok((M5Shape::Int { bits, signed }, _)), M5Sym::Int { term, bits: src_bits, signed: src_signed }) =
                        (resolve_m5_type(ty, ctx, 0), iv)
                    {
                        let casted = if bits == 64 && !signed {
                            if src_bits == 64 && !src_signed {
                                term
                            } else {
                                format!("(mod {} 18446744073709551616)", term)
                            }
                        } else if bits == 64 && signed {
                            if src_bits == 64 && !src_signed {
                                format!(
                                    "(ite (>= {} 9223372036854775808) (- {} 18446744073709551616) {})",
                                    term, term, term
                                )
                            } else {
                                term
                            }
                        } else {
                            encode_cast_int_smt(&term, bits, signed)?
                        };
                        Ok(M5Sym::Int {
                            term: casted,
                            bits,
                            signed,
                        })
                    } else {
                        Err(format!("unsupported cast to `{}` in M5 contract", tname))
                    }
                }
            }
        }
        ExprKind::Unary { op, expr: inner } => {
            let v = encode_m5_contract(inner, env, old_env, self_val, ctx, b)?;
            match (op, v) {
                (UnOp::Neg, M5Sym::Int { term, bits, signed }) => Ok(M5Sym::Int {
                    term: encode_wrap64_neg(&term),
                    bits,
                    signed,
                }),
                (UnOp::Neg, M5Sym::Float { term, is_f32 }) => Ok(M5Sym::Float {
                    term: format!("(fp.neg {})", term),
                    is_f32,
                }),
                (UnOp::Not, M5Sym::Bool(t)) => Ok(M5Sym::Bool(format!("(not {})", t))),
                (UnOp::BitNot, M5Sym::Int { term, bits, signed }) => {
                    let res_t = if bits == 64 && !signed {
                        format!("(- 18446744073709551615 {})", term)
                    } else {
                        let raw = format!("(- (- 1) {})", term);
                        if bits < 64 {
                            encode_cast_int_smt(&raw, bits, signed)?
                        } else {
                            raw
                        }
                    };
                    Ok(M5Sym::Int {
                        term: res_t,
                        bits,
                        signed,
                    })
                }
                _ => Err("unsupported unary op in M5 contract".into()),
            }
        }
        ExprKind::Binary { op, left, right } => {
            let lv = encode_m5_contract(left, env, old_env, self_val, ctx, b)?;
            let rv = encode_m5_contract(right, env, old_env, self_val, ctx, b)?;
            encode_m5_binop_ast(*op, lv, rv, b)
        }
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            let cv = encode_m5_contract(cond, env, old_env, self_val, ctx, b)?;
            let tb = then_block
                .tail
                .as_ref()
                .ok_or("if contract branch needs tail expr")?;
            let eb = else_branch
                .as_ref()
                .ok_or("if contract needs else branch")?;
            let tv = encode_m5_contract(tb, env, old_env, self_val, ctx, b)?;
            let ev = encode_m5_contract(eb, env, old_env, self_val, ctx, b)?;
            b.merge_sym(cv.as_bool()?, &tv, &ev)
        }
        _ => Err("unsupported expression in M5 contract".into()),
    }
}

fn wrap_scalar_term(term: String, shape: &M5Shape) -> M5Sym {
    match shape {
        M5Shape::Int { bits, signed } => M5Sym::Int {
            term,
            bits: *bits,
            signed: *signed,
        },
        M5Shape::Bool => M5Sym::Bool(term),
        M5Shape::Float64 => M5Sym::Float { term, is_f32: false },
        M5Shape::Float32 => M5Sym::Float { term, is_f32: true },
        _ => M5Sym::Int {
            term,
            bits: 64,
            signed: true,
        },
    }
}

fn encode_m5_binop_ast(
    op: BinOp,
    lv: M5Sym,
    rv: M5Sym,
    b: &mut M5SmtBuilder,
) -> Result<M5Sym, String> {
    match (lv, rv) {
        (
            M5Sym::Int {
                term: l,
                bits: lb,
                signed: ls,
            },
            M5Sym::Int {
                term: r,
                bits: rb,
                signed: rs,
            },
        ) => {
            let is_u64 = (lb == 64 && !ls) || (rb == 64 && !rs);
            match op {
            BinOp::Add => Ok(M5Sym::Int {
                term: format!("(+ {} {})", l, r),
                bits: 64,
                signed: !is_u64,
            }),
            BinOp::Sub => Ok(M5Sym::Int {
                term: format!("(- {} {})", l, r),
                bits: 64,
                signed: !is_u64,
            }),
            BinOp::Mul => Ok(M5Sym::Int {
                term: format!("(* {} {})", l, r),
                bits: 64,
                signed: !is_u64,
            }),
            BinOp::Div => Ok(M5Sym::Int {
                term: encode_smt_tdiv(&l, &r),
                bits: 64,
                signed: !is_u64,
            }),
            BinOp::Mod => Ok(M5Sym::Int {
                term: encode_smt_tmod(&l, &r),
                bits: 64,
                signed: !is_u64,
            }),
            BinOp::Eq => Ok(M5Sym::Bool(format!("(= {} {})", l, r))),
            BinOp::Ne => Ok(M5Sym::Bool(format!("(not (= {} {}))", l, r))),
            BinOp::Lt => Ok(M5Sym::Bool(format!("(< {} {})", l, r))),
            BinOp::Le => Ok(M5Sym::Bool(format!("(<= {} {})", l, r))),
            BinOp::Gt => Ok(M5Sym::Bool(format!("(> {} {})", l, r))),
            BinOp::Ge => Ok(M5Sym::Bool(format!("(>= {} {})", l, r))),
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => {
                b.uses_bv = true;
                let bv_op = match op {
                    BinOp::BitAnd => "bvand",
                    BinOp::BitOr => "bvor",
                    BinOp::BitXor => "bvxor",
                    BinOp::Shl => "bvshl",
                    BinOp::Shr => if is_u64 { "bvlshr" } else { "bvashr" },
                    _ => unreachable!(),
                };
                let term = encode_m5_bv64_binop(bv_op, &l, &r, is_u64, b);
                Ok(M5Sym::Int {
                    term,
                    bits: 64,
                    signed: !is_u64,
                })
            }
            _ => Err(format!("unsupported int binop {:?} in M5 contract", op)),
            }
        }
        (M5Sym::Bool(l), M5Sym::Bool(r)) => match op {
            BinOp::And => Ok(M5Sym::Bool(format!("(and {} {})", l, r))),
            BinOp::Or => Ok(M5Sym::Bool(format!("(or {} {})", l, r))),
            BinOp::Implies => Ok(M5Sym::Bool(format!("(=> {} {})", l, r))),
            BinOp::Eq => Ok(M5Sym::Bool(format!("(= {} {})", l, r))),
            BinOp::Ne => Ok(M5Sym::Bool(format!("(not (= {} {}))", l, r))),
            _ => Err(format!("unsupported bool binop {:?} in M5 contract", op)),
        },
        (
            M5Sym::Float {
                term: l,
                is_f32: lf,
            },
            M5Sym::Float {
                term: r,
                is_f32: rf,
            },
        ) => {
            b.uses_fp = true;
            let (lt, rt, is_f32) = if lf == rf {
                (l, r, lf)
            } else if lf {
                (l, format!("((_ to_fp 8 24) RNE {})", r), true)
            } else {
                (format!("((_ to_fp 8 24) RNE {})", l), r, true)
            };
            match op {
                BinOp::Add => Ok(M5Sym::Float {
                    term: format!("(fp.add RNE {} {})", lt, rt),
                    is_f32,
                }),
                BinOp::Sub => Ok(M5Sym::Float {
                    term: format!("(fp.sub RNE {} {})", lt, rt),
                    is_f32,
                }),
                BinOp::Mul => Ok(M5Sym::Float {
                    term: format!("(fp.mul RNE {} {})", lt, rt),
                    is_f32,
                }),
                BinOp::Div => Ok(M5Sym::Float {
                    term: format!("(fp.div RNE {} {})", lt, rt),
                    is_f32,
                }),
                BinOp::Eq => Ok(M5Sym::Bool(format!("(fp.eq {} {})", lt, rt))),
                BinOp::Ne => Ok(M5Sym::Bool(format!("(not (fp.eq {} {}))", lt, rt))),
                BinOp::Lt => Ok(M5Sym::Bool(format!("(fp.lt {} {})", lt, rt))),
                BinOp::Le => Ok(M5Sym::Bool(format!("(fp.leq {} {})", lt, rt))),
                BinOp::Gt => Ok(M5Sym::Bool(format!("(fp.gt {} {})", lt, rt))),
                BinOp::Ge => Ok(M5Sym::Bool(format!("(fp.geq {} {})", lt, rt))),
                _ => Err(format!("unsupported float binop {:?} in M5 contract", op)),
            }
        }
        (a, c) => Err(format!(
            "mismatched contract binop operands {:?} vs {:?}",
            a.shape(),
            c.shape()
        )),
    }
}

fn assume_record_invariants(
    val: &M5Sym,
    ctx: &M5Ctx<'_>,
    b: &mut M5SmtBuilder,
) -> Result<(), String> {
    if let M5Sym::Record { name, fields } = val {
        for fv in fields.values() {
            assume_record_invariants(fv, ctx, b)?;
        }
        if let Some(rdecl) = ctx.records.get(name) {
            for f in &rdecl.fields {
                if let Some(fv) = fields.get(&f.name) {
                    if rdecl.type_params.is_empty()
                        && let Ok((_, fpreds)) = resolve_m5_type(&f.ty, ctx, 0)
                    {
                        for fp in &fpreds {
                            let pred = encode_m5_contract(fp, &BTreeMap::new(), None, Some(fv), ctx, b)?;
                            b.assert_formula(pred.as_bool()?.to_string());
                        }
                    }
                    if let Some(fp) = &f.predicate {
                        let pred = encode_m5_contract(fp, fields, None, Some(fv), ctx, b)?;
                        b.assert_formula(pred.as_bool()?.to_string());
                    }
                }
            }
            for wc in &rdecl.where_clauses {
                let pred = encode_m5_contract(wc, fields, None, Some(val), ctx, b)?;
                b.assert_formula(pred.as_bool()?.to_string());
            }
        }
    }
    Ok(())
}

fn collect_record_obligations(
    rc: &str,
    val: &M5Sym,
    ctx: &M5Ctx<'_>,
    b: &mut M5SmtBuilder,
    obligations: &mut Vec<(String, String)>,
) -> Result<(), String> {
    if let M5Sym::Record { name, fields } = val {
        if let Some(rdecl) = ctx.records.get(name) {
            for f in &rdecl.fields {
                if let Some(fv) = fields.get(&f.name) {
                    if rdecl.type_params.is_empty()
                        && let Ok((_, fpreds)) = resolve_m5_type(&f.ty, ctx, 0)
                    {
                        for fp in &fpreds {
                            let pred = encode_m5_contract(fp, &BTreeMap::new(), None, Some(fv), ctx, b)?;
                            obligations.push((
                                format!("record `{}.{}` field type refinement", name, f.name),
                                implies_cond(rc, pred.as_bool()?),
                            ));
                        }
                    }
                    if let Some(fp) = &f.predicate {
                        let pred = encode_m5_contract(fp, fields, None, Some(fv), ctx, b)?;
                        obligations.push((
                            format!("record `{}.{}` field invariant", name, f.name),
                            implies_cond(rc, pred.as_bool()?),
                        ));
                    }
                }
            }
            for wc in &rdecl.where_clauses {
                let pred = encode_m5_contract(wc, fields, None, Some(val), ctx, b)?;
                obligations.push((
                    format!("record `{}` where invariant", name),
                    implies_cond(rc, pred.as_bool()?),
                ));
            }
        }
    }
    Ok(())
}

fn clean_m5_model(raw: BTreeMap<String, String>) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for (k, v) in raw {
        if let Some(pname) = k.strip_prefix("__m5_p_") {
            out.insert(
                pname
                    .replace("__fld__", ".")
                    .replace("__len", ".len")
                    .replace("__tag", ".tag"),
                v,
            );
        }
    }
    out
}

/// Runs Milestone 4–5 MIR verification across every top-level function in `program`.
pub fn verify_program_via_mir_m5(program: &Program) -> MirVerifyReport {
    let mir_prog: MirProgram = lower_program_to_mir(program);
    let mut decl_map = BTreeMap::new();
    let mut type_aliases = BTreeMap::new();
    let mut records = BTreeMap::new();
    let mut enums = BTreeMap::new();
    let mut consts = BTreeMap::new();
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                decl_map.insert(f.name.clone(), f);
            }
            Item::Impl(imp) if imp.type_params.is_empty() => {
                let tname = imp.target_ty.display_name();
                if !tname.contains('[') {
                    for m in &imp.methods {
                        if m.type_params.is_empty() && !m.is_ghost {
                            decl_map.insert(format!("{}.{}", tname, m.name), m);
                        }
                    }
                }
            }
            Item::TypeAlias(ta) => {
                type_aliases.insert(ta.name.clone(), ta);
            }
            Item::Record(r) => {
                records.insert(r.name.clone(), r);
            }
            Item::Enum(e) => {
                enums.insert(e.name.clone(), e);
            }
            Item::Const(c) => {
                consts.insert(c.name.clone(), c);
            }
            _ => {}
        }
    }
    let ctx = M5Ctx {
        decl_map: &decl_map,
        type_aliases: &type_aliases,
        records: &records,
        enums: &enums,
        consts: &consts,
    };
    let mut results = Vec::new();
    for mf in &mir_prog.functions {
        let Some(decl) = decl_map.get(&mf.name).copied() else {
            continue;
        };
        let outcome = verify_single_fn_m5(decl, mf, &ctx, false);
        results.push(MirFnVerifyResult {
            fn_name: mf.name.clone(),
            outcome,
        });
    }
    MirVerifyReport { results }
}

pub(super) fn verify_single_fn_via_mir_m5_hybrid(
    decl: &FnDecl,
    mf: &MirFunction,
    ctx: &M5Ctx<'_>,
) -> MirVerifyOutcome {
    verify_single_fn_m5(decl, mf, ctx, true)
}

fn extract_list_elem_preds(ty: &TypeExpr, ctx: &M5Ctx<'_>) -> Vec<Expr> {
    if let TypeExpr::Named { name, args, .. } = ty {
        if name == "List" && args.len() == 1 {
            if let Ok((_, preds)) = resolve_m5_type(&args[0], ctx, 0) {
                return preds;
            }
        }
    }
    Vec::new()
}

fn extract_enum_variant_preds(ty: &TypeExpr, ctx: &M5Ctx<'_>) -> Vec<(usize, Vec<Expr>)> {
    if let TypeExpr::Named { name, args, .. } = ty {
        if name == "Option" && args.len() == 1 {
            if let Ok((_, preds)) = resolve_m5_type(&args[0], ctx, 0) {
                if !preds.is_empty() {
                    return vec![(0, preds)];
                }
            }
        } else if name == "Result" && args.len() == 2 {
            let mut out = Vec::new();
            if let Ok((_, opreds)) = resolve_m5_type(&args[0], ctx, 0) {
                if !opreds.is_empty() {
                    out.push((0, opreds));
                }
            }
            if let Ok((_, epreds)) = resolve_m5_type(&args[1], ctx, 0) {
                if !epreds.is_empty() {
                    out.push((1, epreds));
                }
            }
            return out;
        }
    }
    Vec::new()
}

fn collect_local_list_elem_preds(
    blk: &Block,
    ctx: &M5Ctx<'_>,
    out: &mut BTreeMap<String, Vec<Expr>>,
) {
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Let { name, ty: Some(t), .. } => {
                let preds = extract_list_elem_preds(t, ctx);
                if !preds.is_empty() {
                    out.insert(name.clone(), preds);
                }
            }
            Stmt::Expr { expr, .. } => {
                if let ExprKind::If { then_block, else_branch, .. } = &expr.kind {
                    collect_local_list_elem_preds(then_block, ctx, out);
                    if let Some(eb) = else_branch {
                        if let ExprKind::Block(eblk) = &eb.kind {
                            collect_local_list_elem_preds(eblk, ctx, out);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn shape_has_record_invariant(shape: &M5Shape, ctx: &M5Ctx<'_>) -> bool {
    match shape {
        M5Shape::Record { name, fields } => {
            if let Some(rd) = ctx.records.get(name) {
                if !rd.where_clauses.is_empty()
                    || rd.fields.iter().any(|f| f.predicate.is_some())
                {
                    return true;
                }
            }
            fields.values().any(|fs| shape_has_record_invariant(fs, ctx))
        }
        M5Shape::Enum { variants, .. } => variants
            .iter()
            .any(|(_, ps)| ps.iter().any(|p| shape_has_record_invariant(p, ctx))),
        M5Shape::Tuple(es) => es.iter().any(|e| shape_has_record_invariant(e, ctx)),
        M5Shape::List { elem } => shape_has_record_invariant(elem, ctx),
        _ => false,
    }
}

fn m5_detect_unit_for_idx_slot(mf: &MirFunction, lp: &MirLoopInfo) -> Option<String> {
    let hdr_bb = mf.blocks.get(lp.hdr_bb.0 as usize)?;
    if !hdr_bb.label.starts_with("for_hdr") {
        return None;
    }
    let idx_slot = hdr_bb.insts.iter().find_map(|inst| match inst {
        MirInst::LoadLocal { name, .. } if name.starts_with("__for_idx") => Some(name.clone()),
        _ => None,
    })?;
    // Verify the only write to `idx_slot` inside `lp.loop_blocks` is a unit `+ 1` step in `for_step`.
    let mut step_writes = 0usize;
    for &bid in &lp.loop_blocks {
        let bb = mf.blocks.get(bid.0 as usize)?;
        for (i, inst) in bb.insts.iter().enumerate() {
            if let MirInst::StoreLocal { name, val } = inst
                && name == &idx_slot
            {
                if !bb.label.starts_with("for_step") {
                    return None;
                }
                let is_plus_one = i >= 2
                    && matches!(
                        (&bb.insts[i - 2], &bb.insts[i - 1]),
                        (
                            MirInst::ConstInt { dst: one_v, val: 1 },
                            MirInst::BinOp {
                                dst: add_v,
                                op,
                                rhs,
                                ..
                            }
                        ) if add_v == val && op == "Add" && rhs == one_v
                    );
                if !is_plus_one {
                    return None;
                }
                step_writes += 1;
            }
        }
    }
    (step_writes == 1).then_some(idx_slot)
}

fn m5_topological_order(mf: &MirFunction) -> Result<(Vec<usize>, BTreeMap<usize, usize>), String> {
    let mut loop_by_hdr: BTreeMap<usize, usize> = BTreeMap::new();
    let mut all_loop_blocks: BTreeSet<BlockId> = BTreeSet::new();
    for (li, lp) in mf.loops.iter().enumerate() {
        if lp.has_nested_loop {
            return Err("nested loop not supported in M5 MIR verifier".into());
        }
        if lp.has_break || lp.has_continue {
            return Err("loop with break/continue not supported in M5 MIR verifier".into());
        }
        if lp.cond_has_side_effect_or_exit {
            return Err("loop condition with side effects not supported in M5 MIR verifier".into());
        }
        if lp.invariants.is_empty() {
            return Err("loop without explicit `invariant` clause not supported in M5 MIR verifier".into());
        }
        if lp.decreases.is_none() && m5_detect_unit_for_idx_slot(mf, lp).is_none() {
            return Err("loop without explicit `decreases` (or unit-step `for`) not supported in M5 MIR verifier".into());
        }
        let hdr_idx = lp.hdr_bb.0 as usize;
        if loop_by_hdr.insert(hdr_idx, li).is_some() {
            return Err("duplicate loop header block in MIR".into());
        }
        for &b in &lp.loop_blocks {
            if !all_loop_blocks.insert(b) {
                return Err("overlapping loop blocks not supported in M5 MIR verifier".into());
            }
        }
    }
    let n = mf.blocks.len();
    let mut indeg = vec![0usize; n];
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (bi, bb) in mf.blocks.iter().enumerate() {
        for (target, _) in terminator_edges(&bb.term) {
            let ti = target.0 as usize;
            if ti < n {
                if let Some(&li) = loop_by_hdr.get(&ti)
                    && mf.loops[li].loop_blocks.contains(&BlockId(bi as u32))
                {
                    continue;
                }
                adj[bi].push(ti);
                indeg[ti] += 1;
            }
        }
    }
    let mut q = VecDeque::new();
    for (bi, &d) in indeg.iter().enumerate() {
        if d == 0 {
            q.push_back(bi);
        }
    }
    let mut topo = Vec::with_capacity(n);
    while let Some(u) = q.pop_front() {
        topo.push(u);
        for &v in &adj[u] {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                q.push_back(v);
            }
        }
    }
    if topo.len() != n {
        return Err("CFG has cycle not covered by declared M5 loops".into());
    }
    Ok((topo, loop_by_hdr))
}

fn build_m5_loop_env(
    slots: &BTreeMap<String, M5Sym>,
    var_map: &BTreeMap<String, String>,
) -> BTreeMap<String, M5Sym> {
    let mut env = slots.clone();
    for (src_name, slot_name) in var_map {
        if let Some(sv) = slots.get(slot_name) {
            env.insert(src_name.clone(), sv.clone());
        }
    }
    env
}

fn verify_single_fn_m5(
    decl: &FnDecl,
    mf: &MirFunction,
    ctx: &M5Ctx<'_>,
    require_post_contract: bool,
) -> MirVerifyOutcome {
    if !decl.type_params.is_empty() || decl.is_ghost {
        return MirVerifyOutcome::Unsupported("generic or ghost fn".into());
    }
    if let Err(ir_errs) = verify_mir_fn(mf) {
        return MirVerifyOutcome::IrInvalid(ir_errs.into_iter().map(|e| e.message).collect());
    }
    if mf.blocks.is_empty() || mf.blocks.len() > 256 {
        return MirVerifyOutcome::Unsupported("empty or oversized MIR CFG in M5".into());
    }
    for bb in &mf.blocks {
        for inst in &bb.insts {
            if let MirInst::Unsupported { reason, .. } = inst {
                if reason != "non-exhaustive match fallthrough" {
                    return MirVerifyOutcome::Unsupported(reason.clone());
                }
            }
        }
    }

    let self_tmap: BTreeMap<String, TypeExpr> = mf
        .name
        .split_once('.')
        .map(|(tname, _)| {
            let mut m = BTreeMap::new();
            m.insert(
                "Self".into(),
                TypeExpr::Named {
                    name: tname.to_string(),
                    version: None,
                    args: Vec::new(),
                    span: Span::default(),
                },
            );
            m
        })
        .unwrap_or_default();

    let mut b = M5SmtBuilder::new();
    let mut entry_env: BTreeMap<String, M5Sym> = BTreeMap::new();
    let mut inout_params: Vec<String> = Vec::new();
    for p in &decl.params {
        let p_eff_ty = subst_m5_type_expr(&p.effective_type(), &self_tmap);
        let (pshape, ppreds) = match resolve_m5_type(&p_eff_ty, ctx, 0) {
            Ok(v) => v,
            Err(r) => return MirVerifyOutcome::Unsupported(r),
        };
        let pkey = format!("__m5_p_{}", smt_ident(&p.name));
        let psym = match b.declare_shape(&pkey, &pshape, true) {
            Ok(v) => v,
            Err(r) => return MirVerifyOutcome::Unsupported(r),
        };
        if let Err(r) = assume_record_invariants(&psym, ctx, &mut b) {
            return MirVerifyOutcome::Unsupported(r);
        }
        for pred in &ppreds {
            match encode_m5_contract(pred, &BTreeMap::new(), None, Some(&psym), ctx, &mut b) {
                Ok(pv) => match pv.as_bool() {
                    Ok(pb) => b.assert_formula(pb.to_string()),
                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                },
                Err(r) => return MirVerifyOutcome::Unsupported(r),
            }
        }
        if let Some(pp) = &p.predicate {
            match encode_m5_contract(pp, &entry_env, None, Some(&psym), ctx, &mut b) {
                Ok(pv) => match pv.as_bool() {
                    Ok(pb) => b.assert_formula(pb.to_string()),
                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                },
                Err(r) => return MirVerifyOutcome::Unsupported(r),
            }
        }
        if p.is_inout {
            inout_params.push(p.name.clone());
        }
        entry_env.insert(p.name.clone(), psym);
    }

    let ret_ty_subst = decl.ret_ty.as_ref().map(|rt| subst_m5_type_expr(rt, &self_tmap));
    let ret_resolved: Option<(M5Shape, Vec<Expr>)> = match &ret_ty_subst {
        Some(rt) => match resolve_m5_type(rt, ctx, 0) {
            Ok(v) => Some(v),
            Err(r) => return MirVerifyOutcome::Unsupported(r),
        },
        None => None,
    };
    let mut local_list_elem_preds: BTreeMap<String, Vec<Expr>> = BTreeMap::new();
    for p in &decl.params {
        let ep = extract_list_elem_preds(&p.effective_type(), ctx);
        if !ep.is_empty() {
            local_list_elem_preds.insert(p.name.clone(), ep);
        }
    }
    collect_local_list_elem_preds(&decl.body, ctx, &mut local_list_elem_preds);
    let ret_list_elem_preds = decl
        .ret_ty
        .as_ref()
        .map(|rt| extract_list_elem_preds(rt, ctx))
        .unwrap_or_default();
    let ret_enum_var_preds = decl
        .ret_ty
        .as_ref()
        .map(|rt| extract_enum_variant_preds(rt, ctx))
        .unwrap_or_default();

    let has_ret_refinement = ret_resolved
        .as_ref()
        .is_some_and(|(sh, preds)| !preds.is_empty() || shape_has_record_invariant(sh, ctx))
        || !ret_list_elem_preds.is_empty()
        || !ret_enum_var_preds.is_empty()
        || !local_list_elem_preds.is_empty();
    let decreases_expr = extract_decreases_attr(decl);
    if require_post_contract
        && decl.ensures.is_empty()
        && !has_ret_refinement
        && decreases_expr.is_none()
    {
        return MirVerifyOutcome::Unsupported("no postconditions or return refinement".into());
    }

    for req in &decl.requires {
        match encode_m5_contract(req, &entry_env, None, None, ctx, &mut b) {
            Ok(rv) => match rv.as_bool() {
                Ok(rb) => b.assert_formula(rb.to_string()),
                Err(r) => return MirVerifyOutcome::Unsupported(r),
            },
            Err(r) => return MirVerifyOutcome::Unsupported(r),
        }
    }

    let entry_decreases_term: Option<String> = if let Some(ref dec_e) = decreases_expr {
        match encode_m5_contract(dec_e, &entry_env, None, None, ctx, &mut b)
            .and_then(|v| v.as_int().map(|s| s.to_string()))
        {
            Ok(t) => Some(t),
            Err(r) => return MirVerifyOutcome::Unsupported(r),
        }
    } else {
        None
    };

    let (topo, loop_by_hdr) = match m5_topological_order(mf) {
        Ok(t) => t,
        Err(r) => return MirVerifyOutcome::Unsupported(r),
    };
    let bb_idx_map: BTreeMap<BlockId, usize> = mf
        .blocks
        .iter()
        .enumerate()
        .map(|(i, bb)| (bb.id, i))
        .collect();
    let mut loop_for_idx_init: BTreeMap<usize, (String, String)> = BTreeMap::new();
    let mut loop_dec_havoc: BTreeMap<usize, String> = BTreeMap::new();
    let mut loop_body_to_idx: BTreeMap<usize, usize> = BTreeMap::new();
    for (li, lp) in mf.loops.iter().enumerate() {
        if let Some(body_bb) = lp.body_bb {
            loop_body_to_idx.insert(bb_idx_map[&body_bb], li);
        }
    }

    struct InEdge {
        cond: String,
        args: Vec<M5Sym>,
        slots: BTreeMap<String, M5Sym>,
        tag_eq: BTreeMap<String, usize>,
        tag_ne: BTreeMap<String, BTreeSet<usize>>,
    }
    let mut incoming: BTreeMap<usize, Vec<InEdge>> = BTreeMap::new();
    let mut val_syms: BTreeMap<MirVal, M5Sym> = BTreeMap::new();
    let mut tag_eq_vals: BTreeMap<MirVal, (String, usize)> = BTreeMap::new();
    let mut list_lit_elems: BTreeMap<MirVal, Vec<M5Sym>> = BTreeMap::new();
    let mut obligations: Vec<(String, String)> = Vec::new();
    let mut mul_obligations: Vec<(String, String)> = Vec::new();
    let mut returns: Vec<(String, Option<M5Sym>, BTreeMap<String, M5Sym>)> = Vec::new();

    for &bb_idx in &topo {
        let bb = &mf.blocks[bb_idx];
        let (rc, mut slots, cur_tag_eq, cur_tag_ne) = if bb_idx == 0 {
            (
                "true".to_string(),
                entry_env.clone(),
                BTreeMap::new(),
                BTreeMap::new(),
            )
        } else {
            let Some(edges) = incoming.get(&bb_idx) else {
                continue;
            };
            if edges.is_empty() {
                continue;
            }
            let rc = if edges.len() == 1 {
                edges[0].cond.clone()
            } else {
                let raw_or = format!(
                    "(or {})",
                    edges
                        .iter()
                        .map(|e| e.cond.as_str())
                        .collect::<Vec<_>>()
                        .join(" ")
                );
                b.bind_fresh("rc", "Bool", raw_or)
            };
            // Intersect exact enum tag facts across incoming edges.
            let mut merged_tag_eq = edges[0].tag_eq.clone();
            let mut merged_tag_ne = edges[0].tag_ne.clone();
            for edge in &edges[1..] {
                merged_tag_eq.retain(|k, v| edge.tag_eq.get(k) == Some(v));
                merged_tag_ne.retain(|k, s| {
                    if let Some(es) = edge.tag_ne.get(k) {
                        s.retain(|vi| es.contains(vi));
                        !s.is_empty()
                    } else {
                        false
                    }
                });
            }
            // Merge block params across incoming edges.
            for (pidx, bp) in bb.params.iter().enumerate() {
                let mut acc = edges[0].args[pidx].clone();
                for edge in &edges[1..] {
                    match b.merge_sym(&edge.cond, &edge.args[pidx], &acc) {
                        Ok(m) => acc = m,
                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                    }
                }
                val_syms.insert(bp.val, acc);
            }
            // Merge local slots across incoming edges.
            let mut all_keys = BTreeSet::new();
            for e in edges {
                all_keys.extend(e.slots.keys().cloned());
            }
            let mut merged_slots = BTreeMap::new();
            for k in all_keys {
                let present: Vec<&InEdge> =
                    edges.iter().filter(|e| e.slots.contains_key(&k)).collect();
                if present.is_empty() {
                    continue;
                }
                let mut acc = present[0].slots[&k].clone();
                for edge in &present[1..] {
                    match b.merge_sym(&edge.cond, &edge.slots[&k], &acc) {
                        Ok(m) => acc = m,
                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                    }
                }
                merged_slots.insert(k, acc);
            }
            (rc, merged_slots, merged_tag_eq, merged_tag_ne)
        };

        // Sound Floyd-Hoare inductive loop cutpoint at loop headers!
        if let Some(&li) = loop_by_hdr.get(&bb_idx) {
            let lp = &mf.loops[li];
            let entry_loop_env = build_m5_loop_env(&slots, &lp.entry_var_map);
            for (ii, inv) in lp.invariants.iter().enumerate() {
                let ib = match encode_m5_contract(inv, &entry_loop_env, None, None, ctx, &mut b)
                    .and_then(|v| v.as_bool().map(|s| s.to_string()))
                {
                    Ok(ib) => ib,
                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                };
                // Check loop entry invariant IMMEDIATELY before assuming any havoc'd loop invariants
                // (prevents an invariant over unmodified variables from proving itself!).
                let ob = implies_cond(&rc, &ib);
                match b.check_obligation(&ob) {
                    SmtOutcome::Proved => {}
                    SmtOutcome::Counterexample(ce) => {
                        return MirVerifyOutcome::Refuted {
                            clause: format!("loop invariant #{} entry check", ii + 1),
                            counterexample: clean_m5_model(ce),
                        };
                    }
                    SmtOutcome::Unknown(r) => {
                        return MirVerifyOutcome::Unknown(format!(
                            "loop invariant #{} entry check undetermined: {}",
                            ii + 1,
                            r
                        ));
                    }
                }
            }
            let unit_for_idx = m5_detect_unit_for_idx_slot(mf, lp);
            if let Some(ref islot) = unit_for_idx {
                if let Some(iv) = slots.get(islot) {
                    if let Ok(iterm) = iv.as_int() {
                        loop_for_idx_init.insert(li, (islot.clone(), iterm.to_string()));
                    }
                }
            }
            let mut modified_slots = BTreeSet::new();
            for &lbid in &lp.loop_blocks {
                let lbb = &mf.blocks[lbid.0 as usize];
                for linst in &lbb.insts {
                    match linst {
                        MirInst::StoreLocal { name, .. } => {
                            modified_slots.insert(name.clone());
                        }
                        MirInst::MethodCall { inout_slot: Some(name), .. } => {
                            modified_slots.insert(name.clone());
                        }
                        _ => {}
                    }
                }
            }
            for mslot in &modified_slots {
                if let Some(orig_sym) = slots.get(mslot).cloned() {
                    let hkey = b.fresh(&format!("lh_{}", smt_ident(mslot)));
                    let hsym = match b.declare_shape(&hkey, &orig_sym.shape(), false) {
                        Ok(s) => s,
                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                    };
                    if let Err(r) = assume_record_invariants(&hsym, ctx, &mut b) {
                        return MirVerifyOutcome::Unsupported(r);
                    }
                    slots.insert(mslot.clone(), hsym);
                }
            }
            let havoc_loop_env = build_m5_loop_env(&slots, &lp.entry_var_map);
            for inv in &lp.invariants {
                match encode_m5_contract(inv, &havoc_loop_env, None, None, ctx, &mut b)
                    .and_then(|v| v.as_bool().map(|s| s.to_string()))
                {
                    Ok(ib) => b.assert_formula(implies_cond(&rc, &ib)),
                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                }
            }
            if let Some((islot, init_term)) = loop_for_idx_init.get(&li) {
                if let Some(hv) = slots.get(islot)
                    && let Ok(hterm) = hv.as_int()
                {
                    b.assert_formula(implies_cond(&rc, &format!("(>= {} {})", hterm, init_term)));
                }
            }
            if let Some(ref dec_e) = lp.decreases {
                match encode_m5_contract(dec_e, &havoc_loop_env, None, None, ctx, &mut b)
                    .and_then(|v| v.as_int().map(|s| s.to_string()))
                {
                    Ok(dt) => {
                        loop_dec_havoc.insert(li, dt);
                    }
                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                }
            }
        }
        if let Some(&li) = loop_body_to_idx.get(&bb_idx) {
            if let Some(dec_h) = loop_dec_havoc.get(&li) {
                obligations.push((
                    "loop decreases non-negative on body entry".into(),
                    implies_cond(&rc, &format!("(>= {} 0)", dec_h)),
                ));
            }
        }

        let mut block_dead = false;
        for inst in &bb.insts {
            match inst {
                MirInst::ConstInt { dst, val } => {
                    let term = if *val < 0 {
                        format!("(- {})", val.unsigned_abs())
                    } else {
                        val.to_string()
                    };
                    val_syms.insert(
                        *dst,
                        M5Sym::Int {
                            term,
                            bits: 64,
                            signed: true,
                        },
                    );
                }
                MirInst::ConstBool { dst, val } => {
                    val_syms.insert(*dst, M5Sym::Bool(if *val { "true" } else { "false" }.into()));
                }
                MirInst::ConstFloat { dst, val } => {
                    b.uses_fp = true;
                    let term = match format_fp_const(*val, false) {
                        Ok(t) => t,
                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                    };
                    val_syms.insert(*dst, M5Sym::Float { term, is_f32: false });
                }
                MirInst::ConstUnit { dst } => {
                    val_syms.insert(
                        *dst,
                        M5Sym::Int {
                            term: "0".into(),
                            bits: 64,
                            signed: true,
                        },
                    );
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    let Some(sv) = slots.get(name).cloned() else {
                        return MirVerifyOutcome::Unsupported(format!(
                            "uninitialized local slot `{}` in M5",
                            name
                        ));
                    };
                    val_syms.insert(*dst, sv);
                }
                MirInst::StoreLocal { name, val } => {
                    let Some(sv) = val_syms.get(val).cloned() else {
                        return MirVerifyOutcome::Unsupported("missing SSA value for StoreLocal".into());
                    };
                    if let (Some(epreds), Some(elems)) =
                        (local_list_elem_preds.get(name), list_lit_elems.get(val))
                    {
                        for (idx, esym) in elems.iter().enumerate() {
                            for ep in epreds {
                                match encode_m5_contract(ep, &BTreeMap::new(), None, Some(esym), ctx, &mut b)
                                    .and_then(|v| v.as_bool().map(|s| s.to_string()))
                                {
                                    Ok(pb) => obligations.push((
                                        format!("list element #{} refinement of `{}`", idx, name),
                                        implies_cond(&rc, &pb),
                                    )),
                                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                                }
                            }
                        }
                    }
                    slots.insert(name.clone(), sv);
                }
                MirInst::UnaryOp {
                    dst, op, operand, ..
                } => {
                    let Some(ov) = val_syms.get(operand).cloned() else {
                        return MirVerifyOutcome::Unsupported("missing unary operand".into());
                    };
                    let res = match (op.as_str(), ov) {
                        ("Neg" | "-", M5Sym::Int { term, bits, signed }) => M5Sym::Int {
                            term: encode_wrap64_neg(&term),
                            bits,
                            signed,
                        },
                        ("Neg" | "-", M5Sym::Float { term, is_f32 }) => M5Sym::Float {
                            term: format!("(fp.neg {})", term),
                            is_f32,
                        },
                        ("Not" | "!", M5Sym::Bool(t)) => M5Sym::Bool(format!("(not {})", t)),
                        ("BitNot" | "~", M5Sym::Int { term, bits, signed }) => {
                            let res_t = if bits == 64 && !signed {
                                format!("(- 18446744073709551615 {})", term)
                            } else {
                                let raw = format!("(- (- 1) {})", term);
                                if bits < 64 {
                                    match encode_cast_int_smt(&raw, bits, signed) {
                                        Ok(c) => c,
                                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                                    }
                                } else {
                                    raw
                                }
                            };
                            M5Sym::Int {
                                term: res_t,
                                bits,
                                signed,
                            }
                        }
                        _ => return MirVerifyOutcome::Unsupported(format!("unsupported unary op `{}`", op)),
                    };
                    val_syms.insert(*dst, res);
                }
                MirInst::BinOp {
                    dst, op, lhs, rhs, ..
                } => {
                    let (Some(lv), Some(rv)) = (val_syms.get(lhs).cloned(), val_syms.get(rhs).cloned()) else {
                        return MirVerifyOutcome::Unsupported("missing binary operands".into());
                    };
                    let res = match encode_m5_mir_binop(
                        op,
                        lv.clone(),
                        rv.clone(),
                        &rc,
                        &mut b,
                        &mut obligations,
                        &mut mul_obligations,
                    ) {
                        Ok(v) => v,
                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                    };
                    if matches!(op.as_str(), "Or" | "||") {
                        if matches!(&lv, M5Sym::Bool(s) if s == "false")
                            && let Some(te) = tag_eq_vals.get(rhs).cloned()
                        {
                            tag_eq_vals.insert(*dst, te);
                        } else if matches!(&rv, M5Sym::Bool(s) if s == "false")
                            && let Some(te) = tag_eq_vals.get(lhs).cloned()
                        {
                            tag_eq_vals.insert(*dst, te);
                        }
                    }
                    val_syms.insert(*dst, res);
                }
                MirInst::CastInt {
                    dst,
                    operand,
                    bits,
                    signed,
                } => {
                    let Some(M5Sym::Int {
                        term,
                        bits: src_bits,
                        signed: src_signed,
                    }) = val_syms.get(operand)
                    else {
                        return MirVerifyOutcome::Unsupported("CastInt on non-Int".into());
                    };
                    let casted = if *bits == 64 && !*signed {
                        if *src_bits == 64 && !*src_signed {
                            term.clone()
                        } else {
                            format!("(mod {} 18446744073709551616)", term)
                        }
                    } else if *bits == 64 && *signed {
                        if *src_bits == 64 && !*src_signed {
                            format!(
                                "(ite (>= {} 9223372036854775808) (- {} 18446744073709551616) {})",
                                term, term, term
                            )
                        } else {
                            term.clone()
                        }
                    } else {
                        match encode_cast_int_smt(term, *bits, *signed) {
                            Ok(t) => t,
                            Err(r) => return MirVerifyOutcome::Unsupported(r),
                        }
                    };
                    val_syms.insert(
                        *dst,
                        M5Sym::Int {
                            term: casted,
                            bits: *bits,
                            signed: *signed,
                        },
                    );
                }
                MirInst::AllocRecord {
                    dst,
                    record,
                    fields,
                    ..
                } => {
                    let mut fsyms = BTreeMap::new();
                    for (fname, fval) in fields {
                        let Some(sv) = val_syms.get(fval).cloned() else {
                            return MirVerifyOutcome::Unsupported("missing record field val".into());
                        };
                        fsyms.insert(fname.clone(), sv);
                    }
                    let rec_sym = M5Sym::Record {
                        name: record.clone(),
                        fields: fsyms,
                    };
                    if let Err(r) =
                        collect_record_obligations(&rc, &rec_sym, ctx, &mut b, &mut obligations)
                    {
                        return MirVerifyOutcome::Unsupported(r);
                    }
                    val_syms.insert(*dst, rec_sym);
                }
                MirInst::FieldLoad {
                    dst, target, field, ..
                } => {
                    let Some(M5Sym::Record { fields, .. }) = val_syms.get(target) else {
                        return MirVerifyOutcome::Unsupported("FieldLoad on non-Record".into());
                    };
                    let Some(fv) = fields.get(field).cloned() else {
                        return MirVerifyOutcome::Unsupported(format!("missing field `{}`", field));
                    };
                    val_syms.insert(*dst, fv);
                }
                MirInst::FieldStore {
                    dst,
                    target,
                    field,
                    val,
                } => {
                    let (Some(M5Sym::Record { name, fields }), Some(fv)) =
                        (val_syms.get(target).cloned(), val_syms.get(val).cloned())
                    else {
                        return MirVerifyOutcome::Unsupported("FieldStore on non-Record".into());
                    };
                    let mut new_fields = fields;
                    new_fields.insert(field.clone(), fv);
                    let updated = M5Sym::Record {
                        name,
                        fields: new_fields,
                    };
                    if let Err(r) =
                        collect_record_obligations(&rc, &updated, ctx, &mut b, &mut obligations)
                    {
                        return MirVerifyOutcome::Unsupported(r);
                    }
                    val_syms.insert(*dst, updated);
                }
                MirInst::AllocEnum {
                    dst,
                    enum_name,
                    variant,
                    fields,
                } => {
                    let (vshapes, vidx) = if enum_name == "Option" {
                        let Some(vidx) = (match variant.as_str() {
                            "Some" => Some(0usize),
                            "None" => Some(1usize),
                            _ => None,
                        }) else {
                            return MirVerifyOutcome::Unsupported(format!("unknown Option variant `{}`", variant));
                        };
                        let payload_shape = if let Some(f0) = fields.first().and_then(|fv| val_syms.get(fv)) {
                            f0.shape()
                        } else if let Some((M5Shape::Enum { name, variants }, _)) = &ret_resolved {
                            if name == "Option" {
                                variants
                                    .first()
                                    .and_then(|(_, ps)| ps.first().cloned())
                                    .unwrap_or(M5Shape::Int { bits: 64, signed: true })
                            } else {
                                M5Shape::Int { bits: 64, signed: true }
                            }
                        } else {
                            M5Shape::Int { bits: 64, signed: true }
                        };
                        (
                            vec![
                                ("Some".into(), vec![payload_shape]),
                                ("None".into(), Vec::new()),
                            ],
                            vidx,
                        )
                    } else if enum_name == "Result" {
                        let Some(vidx) = (match variant.as_str() {
                            "Ok" => Some(0usize),
                            "Err" => Some(1usize),
                            _ => None,
                        }) else {
                            return MirVerifyOutcome::Unsupported(format!("unknown Result variant `{}`", variant));
                        };
                        let (mut ok_sh, mut err_sh) = (
                            M5Shape::Int { bits: 64, signed: true },
                            M5Shape::Int { bits: 64, signed: true },
                        );
                        if let Some((M5Shape::Enum { name, variants }, _)) = &ret_resolved {
                            if name == "Result" && variants.len() == 2 {
                                if let Some(s) = variants[0].1.first() {
                                    ok_sh = s.clone();
                                }
                                if let Some(s) = variants[1].1.first() {
                                    err_sh = s.clone();
                                }
                            }
                        }
                        if vidx == 0 {
                            if let Some(f0) = fields.first().and_then(|fv| val_syms.get(fv)) {
                                ok_sh = f0.shape();
                            }
                        } else if let Some(f0) = fields.first().and_then(|fv| val_syms.get(fv)) {
                            err_sh = f0.shape();
                        }
                        (
                            vec![("Ok".into(), vec![ok_sh]), ("Err".into(), vec![err_sh])],
                            vidx,
                        )
                    } else {
                        let Some(edecl) = ctx.enums.get(enum_name) else {
                            return MirVerifyOutcome::Unsupported(format!("unknown enum `{}`", enum_name));
                        };
                        let (eshape, _) = match resolve_m5_type(
                            &TypeExpr::Named {
                                name: enum_name.clone(),
                                version: None,
                                args: Vec::new(),
                                span: Span::default(),
                            },
                            ctx,
                            0,
                        ) {
                            Ok(v) => v,
                            Err(r) => return MirVerifyOutcome::Unsupported(r),
                        };
                        let M5Shape::Enum {
                            variants: vshapes, ..
                        } = eshape
                        else {
                            return MirVerifyOutcome::Unsupported("expected Enum shape".into());
                        };
                        let Some(vidx) = edecl.variants.iter().position(|v| v.name == *variant) else {
                            return MirVerifyOutcome::Unsupported(format!("unknown variant `{}`", variant));
                        };
                        (vshapes, vidx)
                    };
                    let mut vsyms = Vec::with_capacity(vshapes.len());
                    for (i, (vn, pshapes)) in vshapes.iter().enumerate() {
                        if i == vidx {
                            let mut ps = Vec::with_capacity(fields.len());
                            for fv in fields {
                                let Some(sv) = val_syms.get(fv).cloned() else {
                                    return MirVerifyOutcome::Unsupported("missing enum payload".into());
                                };
                                ps.push(sv);
                            }
                            vsyms.push((vn.clone(), ps));
                        } else {
                            let mut ps = Vec::with_capacity(pshapes.len());
                            for ps_shape in pshapes {
                                let pfx = b.fresh("ep");
                                match b.declare_shape(&pfx, ps_shape, false) {
                                    Ok(sv) => ps.push(sv),
                                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                                }
                            }
                            vsyms.push((vn.clone(), ps));
                        }
                    }
                    val_syms.insert(
                        *dst,
                        M5Sym::Enum {
                            name: enum_name.clone(),
                            tag: vidx.to_string(),
                            variants: vsyms,
                        },
                    );
                }
                MirInst::EnumTagEq {
                    dst,
                    target,
                    variant,
                } => {
                    let Some(M5Sym::Enum {
                        name: enum_name,
                        tag,
                        variants,
                    }) = val_syms.get(target)
                    else {
                        return MirVerifyOutcome::Unsupported("EnumTagEq on non-Enum".into());
                    };
                    let Some(vidx) = variants.iter().position(|(vn, _)| {
                        vn == variant || variant.rsplit('.').next() == Some(vn.as_str())
                    }) else {
                        if matches!(
                            (enum_name.as_str(), variant.as_str()),
                            ("Option", "Ok" | "Err") | ("Result", "Some" | "None")
                        ) {
                            val_syms.insert(*dst, M5Sym::Bool("false".into()));
                            continue;
                        }
                        return MirVerifyOutcome::Unsupported(format!("unknown variant `{}`", variant));
                    };
                    tag_eq_vals.insert(*dst, (tag.clone(), vidx));
                    val_syms.insert(*dst, M5Sym::Bool(format!("(= {} {})", tag, vidx)));
                }
                MirInst::EnumFieldLoad {
                    dst,
                    target,
                    index,
                    ty,
                } => {
                    let Some(M5Sym::Enum {
                        tag, variants, ..
                    }) = val_syms.get(target).cloned()
                    else {
                        return MirVerifyOutcome::Unsupported("EnumFieldLoad on non-Enum".into());
                    };
                    let mut matching: Vec<(usize, M5Sym)> = variants
                        .iter()
                        .enumerate()
                        .filter_map(|(vi, (_, ps))| ps.get(*index).cloned().map(|p| (vi, p)))
                        .collect();
                    if matching.is_empty() {
                        return MirVerifyOutcome::Unsupported("EnumFieldLoad out of range".into());
                    }
                    // Disambiguate heterogeneous enum variants (e.g. `Either[Int, Bool]`)
                    // using path-sensitive `cur_tag_eq` / `cur_tag_ne` facts and `ty`.
                    let acc = if let Some(&exact_vi) = cur_tag_eq.get(&tag)
                        && let Some((_, psym)) = matching.iter().find(|(vi, _)| *vi == exact_vi)
                    {
                        psym.clone()
                    } else {
                        if let Some(excluded) = cur_tag_ne.get(&tag) {
                            let narrowed: Vec<(usize, M5Sym)> = matching
                                .iter()
                                .filter(|(vi, _)| !excluded.contains(vi))
                                .cloned()
                                .collect();
                            if !narrowed.is_empty() {
                                matching = narrowed;
                            }
                        }
                        if matching.len() > 1 {
                            let ty_filtered: Vec<(usize, M5Sym)> = matching
                                .iter()
                                .filter(|(_, s)| match (ty, s) {
                                    (taut_mir::MirType::Bool, M5Sym::Bool(_)) => true,
                                    (taut_mir::MirType::Int, M5Sym::Int { .. }) => true,
                                    (taut_mir::MirType::Float, M5Sym::Float { .. }) => true,
                                    (taut_mir::MirType::Any, _) => true,
                                    _ => false,
                                })
                                .cloned()
                                .collect();
                            if !ty_filtered.is_empty() {
                                matching = ty_filtered;
                            }
                        }
                        let mut merged = matching[0].1.clone();
                        for (vi, psym) in &matching[1..] {
                            if psym.shape() == merged.shape() {
                                match b.merge_sym(&format!("(= {} {})", tag, vi), psym, &merged) {
                                    Ok(m) => merged = m,
                                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                                }
                            }
                        }
                        merged
                    };
                    val_syms.insert(*dst, acc);
                }
                MirInst::AllocTuple { dst, elems } => {
                    let mut es = Vec::with_capacity(elems.len());
                    for e in elems {
                        let Some(sv) = val_syms.get(e).cloned() else {
                            return MirVerifyOutcome::Unsupported("missing tuple elem".into());
                        };
                        es.push(sv);
                    }
                    val_syms.insert(*dst, M5Sym::Tuple(es));
                }
                MirInst::TupleLoad { dst, target, index, .. } => {
                    let Some(M5Sym::Tuple(es)) = val_syms.get(target) else {
                        return MirVerifyOutcome::Unsupported("TupleLoad on non-Tuple".into());
                    };
                    let Some(ev) = es.get(*index).cloned() else {
                        return MirVerifyOutcome::Unsupported("TupleLoad index out of bounds".into());
                    };
                    val_syms.insert(*dst, ev);
                }
                MirInst::AllocList { dst, elems } => {
                    b.uses_array = true;
                    let elem_syms: Vec<M5Sym> = match elems
                        .iter()
                        .map(|e| {
                            val_syms
                                .get(e)
                                .cloned()
                                .ok_or_else(|| "missing list elem".to_string())
                        })
                        .collect::<Result<Vec<_>, _>>()
                    {
                        Ok(v) => v,
                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                    };
                    let eshape = elem_syms
                        .first()
                        .map(|e| e.shape())
                        .unwrap_or(M5Shape::Int {
                            bits: 64,
                            signed: true,
                        });
                    let storage = if let Some((esmt, _)) = eshape.smt_scalar_sort() {
                        let base_arr = b.fresh("larr");
                        let mut arr_term =
                            b.decl_const(base_arr, &format!("(Array Int {})", esmt), None);
                        for (i, es) in elem_syms.iter().enumerate() {
                            let eterm = match es {
                                M5Sym::Int { term, .. } | M5Sym::Float { term, .. } => term.clone(),
                                M5Sym::Bool(t) => t.clone(),
                                _ => {
                                    return MirVerifyOutcome::Unsupported(
                                        "non-scalar list elem".into(),
                                    );
                                }
                            };
                            arr_term = format!("(store {} {} {})", arr_term, i, eterm);
                        }
                        M5ListStorage::Scalar(arr_term)
                    } else if let M5Shape::Record {
                        ref name,
                        ref fields,
                    } = eshape
                        && eshape.is_flat_scalar_record()
                    {
                        let mut field_arrs = BTreeMap::new();
                        for (fname, fsh) in fields {
                            let (fsmt, _) = fsh.smt_scalar_sort().unwrap();
                            let base_arr = b.fresh("larr");
                            let mut arr_term =
                                b.decl_const(base_arr, &format!("(Array Int {})", fsmt), None);
                            for (i, es) in elem_syms.iter().enumerate() {
                                let M5Sym::Record { fields: efs, .. } = es else {
                                    return MirVerifyOutcome::Unsupported(
                                        "mixed List[Record] elem".into(),
                                    );
                                };
                                let fval = efs.get(fname).unwrap();
                                let fterm = match fval {
                                    M5Sym::Int { term, .. } | M5Sym::Float { term, .. } => {
                                        term.clone()
                                    }
                                    M5Sym::Bool(t) => t.clone(),
                                    _ => {
                                        return MirVerifyOutcome::Unsupported(
                                            "non-scalar field in List[Record]".into(),
                                        );
                                    }
                                };
                                arr_term = format!("(store {} {} {})", arr_term, i, fterm);
                            }
                            field_arrs.insert(fname.clone(), (fsh.clone(), arr_term));
                        }
                        M5ListStorage::RecordFields {
                            record_name: name.clone(),
                            field_arrs,
                        }
                    } else {
                        return MirVerifyOutcome::Unsupported("non-scalar AllocList element".into());
                    };
                    let elem_count = elem_syms.len();
                    list_lit_elems.insert(*dst, elem_syms);
                    val_syms.insert(
                        *dst,
                        M5Sym::List {
                            elem_shape: eshape,
                            len: elem_count.to_string(),
                            storage,
                        },
                    );
                }
                MirInst::StoreIndex {
                    target,
                    index,
                    val,
                    ..
                } => {
                    b.uses_array = true;
                    let (
                        Some(M5Sym::List {
                            elem_shape,
                            len,
                            storage,
                        }),
                        Some(iv),
                        Some(nv),
                    ) = (
                        slots.get(target).cloned(),
                        val_syms.get(index).cloned(),
                        val_syms.get(val).cloned(),
                    )
                    else {
                        return MirVerifyOutcome::Unsupported("StoreIndex on non-List".into());
                    };
                    let idx_t = match iv.as_int() {
                        Ok(t) => t,
                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                    };
                    obligations.push((
                        format!("list index write bounds check on `{}` (0 <= idx < len)", target),
                        implies_cond(&rc, &format!("(and (<= 0 {}) (< {} {}))", idx_t, idx_t, len)),
                    ));
                    if let Some(epreds) = local_list_elem_preds.get(target) {
                        for ep in epreds {
                            match encode_m5_contract(ep, &BTreeMap::new(), None, Some(&nv), ctx, &mut b)
                                .and_then(|v| v.as_bool().map(|s| s.to_string()))
                            {
                                Ok(pb) => obligations.push((
                                    format!("list element refinement on `{}` index write", target),
                                    implies_cond(&rc, &pb),
                                )),
                                Err(r) => return MirVerifyOutcome::Unsupported(r),
                            }
                        }
                    }
                    let new_storage = match (storage, &nv) {
                        (M5ListStorage::Scalar(arr), _) => {
                            let nterm = match &nv {
                                M5Sym::Int { term, .. } | M5Sym::Float { term, .. } => term.clone(),
                                M5Sym::Bool(t) => t.clone(),
                                _ => {
                                    return MirVerifyOutcome::Unsupported(
                                        "non-scalar StoreIndex val".into(),
                                    );
                                }
                            };
                            M5ListStorage::Scalar(format!("(store {} {} {})", arr, idx_t, nterm))
                        }
                        (
                            M5ListStorage::RecordFields {
                                record_name,
                                field_arrs,
                            },
                            M5Sym::Record { fields: rfs, .. },
                        ) => {
                            let mut next_farrs = BTreeMap::new();
                            for (fname, (fsh, farr)) in field_arrs {
                                let Some(fv) = rfs.get(&fname) else {
                                    return MirVerifyOutcome::Unsupported(format!(
                                        "missing field `{}` in StoreIndex record",
                                        fname
                                    ));
                                };
                                let fterm = match fv {
                                    M5Sym::Int { term, .. } | M5Sym::Float { term, .. } => {
                                        term.clone()
                                    }
                                    M5Sym::Bool(t) => t.clone(),
                                    _ => {
                                        return MirVerifyOutcome::Unsupported(
                                            "non-scalar StoreIndex record field".into(),
                                        );
                                    }
                                };
                                next_farrs.insert(
                                    fname,
                                    (fsh, format!("(store {} {} {})", farr, idx_t, fterm)),
                                );
                            }
                            M5ListStorage::RecordFields {
                                record_name,
                                field_arrs: next_farrs,
                            }
                        }
                        _ => {
                            return MirVerifyOutcome::Unsupported(
                                "StoreIndex val shape mismatch".into(),
                            );
                        }
                    };
                    slots.insert(
                        target.clone(),
                        M5Sym::List {
                            elem_shape,
                            len,
                            storage: new_storage,
                        },
                    );
                }
                MirInst::LoadIndex {
                    dst, target, index, ..
                } => {
                    let (
                        Some(M5Sym::List {
                            elem_shape,
                            len,
                            storage,
                        }),
                        Some(iv),
                    ) = (val_syms.get(target).cloned(), val_syms.get(index).cloned())
                    else {
                        return MirVerifyOutcome::Unsupported("LoadIndex on non-List".into());
                    };
                    let idx_t = match iv.as_int() {
                        Ok(t) => t,
                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                    };
                    obligations.push((
                        "list index bounds check (0 <= idx < len)".into(),
                        implies_cond(&rc, &format!("(and (<= 0 {}) (< {} {}))", idx_t, idx_t, len)),
                    ));
                    match storage {
                        M5ListStorage::Scalar(arr) => {
                            let sel = format!("(select {} {})", arr, idx_t);
                            val_syms.insert(*dst, wrap_scalar_term(sel, &elem_shape));
                        }
                        M5ListStorage::RecordFields {
                            record_name,
                            field_arrs,
                        } => {
                            let mut fields = BTreeMap::new();
                            for (fname, (fsh, farr)) in field_arrs {
                                let sel = format!("(select {} {})", farr, idx_t);
                                fields.insert(fname, wrap_scalar_term(sel, &fsh));
                            }
                            let rec_sym = M5Sym::Record {
                                name: record_name,
                                fields,
                            };
                            // Assume record `where` invariants on elements loaded from a typed `List[Record]`.
                            let _ = assume_record_invariants(&rec_sym, ctx, &mut b);
                            val_syms.insert(*dst, rec_sym);
                        }
                    }
                }
                MirInst::Call {
                    dst, callee, args, ..
                } => {
                    if callee == "len" && args.len() == 1 {
                        let Some(M5Sym::List { len, .. }) = val_syms.get(&args[0]) else {
                            return MirVerifyOutcome::Unsupported("len() on non-List".into());
                        };
                        val_syms.insert(
                            *dst,
                            M5Sym::Int {
                                term: len.clone(),
                                bits: 64,
                                signed: true,
                            },
                        );
                    } else if callee == "list_filled" && args.len() == 2 {
                        b.uses_array = true;
                        let (Some(nv), Some(vv)) = (val_syms.get(&args[0]), val_syms.get(&args[1])) else {
                            return MirVerifyOutcome::Unsupported("missing list_filled args".into());
                        };
                        let n_t = match nv.as_int() {
                            Ok(t) => t,
                            Err(r) => return MirVerifyOutcome::Unsupported(r),
                        };
                        let eshape = vv.shape();
                        let Some((esmt, _)) = eshape.smt_scalar_sort() else {
                            return MirVerifyOutcome::Unsupported("non-scalar list_filled elem".into());
                        };
                        let vterm = match vv {
                            M5Sym::Int { term, .. } | M5Sym::Float { term, .. } => term.clone(),
                            M5Sym::Bool(t) => t.clone(),
                            _ => return MirVerifyOutcome::Unsupported("non-scalar list_filled elem".into()),
                        };
                        let arr_term = format!("((as const (Array Int {})) {})", esmt, vterm);
                        let len_term = format!("(ite (>= {} 0) {} 0)", n_t, n_t);
                        val_syms.insert(
                            *dst,
                            M5Sym::List {
                                elem_shape: eshape,
                                len: len_term,
                                storage: M5ListStorage::Scalar(arr_term),
                            },
                        );
                    } else if matches!(
                        callee.as_str(),
                        "int_to_f32" | "int_to_float" | "int_to_f64" | "float_to_f32" | "f64_to_f32" | "f32_to_f64"
                    ) && args.len() == 1
                    {
                        b.uses_fp = true;
                        let Some(av) = val_syms.get(&args[0]) else {
                            return MirVerifyOutcome::Unsupported("missing float cast arg".into());
                        };
                        let res = match (callee.as_str(), av) {
                            ("int_to_f32", M5Sym::Int { term, .. }) => M5Sym::Float {
                                term: format!("((_ to_fp 8 24) RNE (to_real {}))", term),
                                is_f32: true,
                            },
                            ("int_to_float" | "int_to_f64", M5Sym::Int { term, .. }) => M5Sym::Float {
                                term: format!("((_ to_fp 11 53) RNE (to_real {}))", term),
                                is_f32: false,
                            },
                            ("float_to_f32" | "f64_to_f32", M5Sym::Float { term, .. }) => M5Sym::Float {
                                term: format!("((_ to_fp 8 24) RNE {})", term),
                                is_f32: true,
                            },
                            ("f32_to_f64", M5Sym::Float { term, .. }) => M5Sym::Float {
                                term: format!("((_ to_fp 11 53) RNE {})", term),
                                is_f32: false,
                            },
                            _ => return MirVerifyOutcome::Unsupported(format!("invalid operand for `{}`", callee)),
                        };
                        val_syms.insert(*dst, res);
                    } else if callee == "is_finite" && args.len() == 1 {
                        let Some(M5Sym::Float { term, .. }) = val_syms.get(&args[0]) else {
                            return MirVerifyOutcome::Unsupported("is_finite() on non-Float".into());
                        };
                        b.uses_fp = true;
                        val_syms.insert(
                            *dst,
                            M5Sym::Bool(format!(
                                "(not (or (fp.isNaN {}) (fp.isInfinite {})))",
                                term, term
                            )),
                        );
                    } else if callee == "__mir_assert" && args.len() == 1 {
                        let Some(M5Sym::Bool(cond_b)) = val_syms.get(&args[0]) else {
                            return MirVerifyOutcome::Unsupported(
                                "__mir_assert() on non-Bool".into(),
                            );
                        };
                        let cond_b = cond_b.clone();
                        let ob = implies_cond(&rc, &cond_b);
                        // Prove assertion BEFORE asserting it into `b` (never circularly assume an unproved assert!).
                        match b.check_obligation(&ob) {
                            SmtOutcome::Proved => {}
                            SmtOutcome::Counterexample(ce) => {
                                return MirVerifyOutcome::Refuted {
                                    clause: "MIR assertion / exhaustive match check".into(),
                                    counterexample: clean_m5_model(ce),
                                };
                            }
                            SmtOutcome::Unknown(r) => {
                                return MirVerifyOutcome::Unknown(format!(
                                    "MIR assertion undetermined: {}",
                                    r
                                ));
                            }
                        }
                        if cond_b == "false" {
                            block_dead = true;
                            break;
                        }
                        b.assert_formula(ob);
                    } else if let Some(cdecl) = ctx.decl_map.get(callee).copied() {
                        if !cdecl.is_pure {
                            return MirVerifyOutcome::Unsupported(format!(
                                "impure callee `{}` unsupported in M5",
                                callee
                            ));
                        }
                        if cdecl.params.len() != args.len() {
                            return MirVerifyOutcome::Unsupported("call arity mismatch".into());
                        }
                        let mut call_env = BTreeMap::new();
                        for (p, av) in cdecl.params.iter().zip(args.iter()) {
                            let Some(sv) = val_syms.get(av).cloned() else {
                                return MirVerifyOutcome::Unsupported("missing call arg".into());
                            };
                            call_env.insert(p.name.clone(), sv);
                        }
                        // Self-recursive call: enforce well-founded `@verify.decreases(measure)`!
                        if callee == &decl.name {
                            let (Some(dec_e), Some(entry_m)) =
                                (&decreases_expr, &entry_decreases_term)
                            else {
                                return MirVerifyOutcome::Unsupported(
                                    "recursive pure fn requires `@verify.decreases(measure)` in M5".into(),
                                );
                            };
                            let call_m = match encode_m5_contract(
                                dec_e, &call_env, None, None, ctx, &mut b,
                            )
                            .and_then(|v| v.as_int().map(|s| s.to_string()))
                            {
                                Ok(t) => t,
                                Err(r) => return MirVerifyOutcome::Unsupported(r),
                            };
                            obligations.push((
                                format!("recursive decreases non-negative on entry of `{}`", callee),
                                implies_cond(&rc, &format!("(>= {} 0)", entry_m)),
                            ));
                            obligations.push((
                                format!("recursive decreases non-negative at call to `{}`", callee),
                                implies_cond(&rc, &format!("(>= {} 0)", call_m)),
                            ));
                            obligations.push((
                                format!("recursive decreases strictly decreasing at call to `{}`", callee),
                                implies_cond(&rc, &format!("(< {} {})", call_m, entry_m)),
                            ));
                        }
                        // Check callee `requires` & param refinements at call site.
                        for req in &cdecl.requires {
                            match encode_m5_contract(req, &call_env, None, None, ctx, &mut b)
                                .and_then(|v| v.as_bool().map(|s| s.to_string()))
                            {
                                Ok(rb) => obligations.push((
                                    format!("precondition of `{}`", callee),
                                    implies_cond(&rc, &rb),
                                )),
                                Err(r) => return MirVerifyOutcome::Unsupported(r),
                            }
                        }
                        let Some(crt) = &cdecl.ret_ty else {
                            return MirVerifyOutcome::Unsupported("unit callee unsupported in M5".into());
                        };
                        let (crshape, crpreds) = match resolve_m5_type(crt, ctx, 0) {
                            Ok(v) => v,
                            Err(r) => return MirVerifyOutcome::Unsupported(r),
                        };
                        let pfx = b.fresh("cret");
                        let ret_sym = match b.declare_shape(&pfx, &crshape, false) {
                            Ok(v) => v,
                            Err(r) => return MirVerifyOutcome::Unsupported(r),
                        };
                        // Assume callee `ensures` & return refinement under reachability `rc`.
                        let mut ens_env = call_env.clone();
                        ens_env.insert("result".into(), ret_sym.clone());
                        for cp in &crpreds {
                            if let Ok(pv) = encode_m5_contract(
                                cp,
                                &BTreeMap::new(),
                                None,
                                Some(&ret_sym),
                                ctx,
                                &mut b,
                            ) {
                                if let Ok(pb) = pv.as_bool() {
                                    b.assert_formula(implies_cond(&rc, pb));
                                }
                            }
                        }
                        for ens in &cdecl.ensures {
                            if let Ok(ev) =
                                encode_m5_contract(ens, &ens_env, Some(&call_env), None, ctx, &mut b)
                            {
                                if let Ok(eb) = ev.as_bool() {
                                    b.assert_formula(implies_cond(&rc, eb));
                                }
                            }
                        }
                        val_syms.insert(*dst, ret_sym);
                    } else {
                        return MirVerifyOutcome::Unsupported(format!(
                            "unknown callee `{}` in M5 MIR verifier",
                            callee
                        ));
                    }
                }
                MirInst::MethodCall {
                    dst,
                    receiver,
                    method,
                    args,
                    inout_slot,
                    ..
                } => {
                    let Some(rv) = val_syms.get(receiver).cloned() else {
                        return MirVerifyOutcome::Unsupported("missing MethodCall receiver".into());
                    };
                    if matches!(method.as_str(), "len" | "byte_len") && args.is_empty() {
                        let M5Sym::List { len, .. } = rv else {
                            return MirVerifyOutcome::Unsupported("MethodCall len() on non-List".into());
                        };
                        val_syms.insert(
                            *dst,
                            M5Sym::Int {
                                term: len,
                                bits: 64,
                                signed: true,
                            },
                        );
                    } else if method == "push" && args.len() == 1 {
                        b.uses_array = true;
                        let M5Sym::List {
                            elem_shape,
                            len,
                            storage: M5ListStorage::Scalar(arr),
                        } = rv
                        else {
                            return MirVerifyOutcome::Unsupported("MethodCall push() on non-scalar List".into());
                        };
                        let Some(nv) = val_syms.get(&args[0]).cloned() else {
                            return MirVerifyOutcome::Unsupported("missing push arg".into());
                        };
                        let nterm = match &nv {
                            M5Sym::Int { term, .. } | M5Sym::Float { term, .. } => term.clone(),
                            M5Sym::Bool(t) => t.clone(),
                            _ => return MirVerifyOutcome::Unsupported("non-scalar push elem".into()),
                        };
                        let new_list = M5Sym::List {
                            elem_shape,
                            len: format!("(+ {} 1)", len),
                            storage: M5ListStorage::Scalar(format!("(store {} {} {})", arr, len, nterm)),
                        };
                        if let Some(slot_name) = inout_slot {
                            slots.insert(slot_name.clone(), new_list.clone());
                        }
                        val_syms.insert(*dst, new_list);
                    } else {
                        let rec_name = match &rv {
                            M5Sym::Record { name, .. } => Some(name.as_str()),
                            M5Sym::Enum { name, .. } => Some(name.as_str()),
                            _ => None,
                        };
                        let cdecl_opt = rec_name.and_then(|n| {
                            ctx.decl_map
                                .get(&format!("{}.{}", n, method))
                                .or_else(|| ctx.decl_map.get(&format!("{}__{}", n, method)))
                                .copied()
                        });
                        let Some(cdecl) = cdecl_opt else {
                            return MirVerifyOutcome::Unsupported(format!(
                                "unknown MethodCall `{}` in M5",
                                method
                            ));
                        };
                        if !cdecl.is_pure || cdecl.params.len() != args.len() + 1 {
                            return MirVerifyOutcome::Unsupported(format!(
                                "impure or arity-mismatched MethodCall `{}` in M5",
                                method
                            ));
                        }
                        let mut call_env = BTreeMap::new();
                        call_env.insert(cdecl.params[0].name.clone(), rv.clone());
                        let mut callee_self_tmap = BTreeMap::new();
                        if let Some(rn) = rec_name {
                            callee_self_tmap.insert(
                                "Self".into(),
                                TypeExpr::Named {
                                    name: rn.to_string(),
                                    version: None,
                                    args: Vec::new(),
                                    span: Span::default(),
                                },
                            );
                        }
                        for (p, av) in cdecl.params.iter().skip(1).zip(args.iter()) {
                            let Some(sv) = val_syms.get(av).cloned() else {
                                return MirVerifyOutcome::Unsupported("missing method call arg".into());
                            };
                            let pty = subst_m5_type_expr(&p.effective_type(), &callee_self_tmap);
                            if let Ok((_, ppreds)) = resolve_m5_type(&pty, ctx, 0) {
                                for pp in &ppreds {
                                    match encode_m5_contract(pp, &BTreeMap::new(), None, Some(&sv), ctx, &mut b)
                                        .and_then(|v| v.as_bool().map(|s| s.to_string()))
                                    {
                                        Ok(pb) => obligations.push((
                                            format!("type refinement of param `{}` in `{}`", p.name, method),
                                            implies_cond(&rc, &pb),
                                        )),
                                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                                    }
                                }
                            }
                            if let Some(pp) = &p.predicate {
                                match encode_m5_contract(pp, &call_env, None, Some(&sv), ctx, &mut b)
                                    .and_then(|v| v.as_bool().map(|s| s.to_string()))
                                {
                                    Ok(pb) => obligations.push((
                                        format!("parameter predicate of `{}` in `{}`", p.name, method),
                                        implies_cond(&rc, &pb),
                                    )),
                                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                                }
                            }
                            call_env.insert(p.name.clone(), sv);
                        }
                        for req in &cdecl.requires {
                            match encode_m5_contract(req, &call_env, None, None, ctx, &mut b)
                                .and_then(|v| v.as_bool().map(|s| s.to_string()))
                            {
                                Ok(rb) => obligations.push((
                                    format!("precondition of method `{}`", method),
                                    implies_cond(&rc, &rb),
                                )),
                                Err(r) => return MirVerifyOutcome::Unsupported(r),
                            }
                        }
                        let Some(crt_raw) = &cdecl.ret_ty else {
                            return MirVerifyOutcome::Unsupported("unit method unsupported in M5".into());
                        };
                        let crt = subst_m5_type_expr(crt_raw, &callee_self_tmap);
                        let (crshape, crpreds) = match resolve_m5_type(&crt, ctx, 0) {
                            Ok(v) => v,
                            Err(r) => return MirVerifyOutcome::Unsupported(r),
                        };
                        let pfx = b.fresh("mret");
                        let ret_sym = match b.declare_shape(&pfx, &crshape, false) {
                            Ok(v) => v,
                            Err(r) => return MirVerifyOutcome::Unsupported(r),
                        };
                        let mut ens_env = call_env.clone();
                        ens_env.insert("result".into(), ret_sym.clone());
                        for cp in &crpreds {
                            if let Ok(pv) = encode_m5_contract(
                                cp,
                                &BTreeMap::new(),
                                None,
                                Some(&ret_sym),
                                ctx,
                                &mut b,
                            ) {
                                if let Ok(pb) = pv.as_bool() {
                                    b.assert_formula(implies_cond(&rc, pb));
                                }
                            }
                        }
                        for ens in &cdecl.ensures {
                            if let Ok(ev) =
                                encode_m5_contract(ens, &ens_env, Some(&call_env), None, ctx, &mut b)
                            {
                                if let Ok(eb) = ev.as_bool() {
                                    b.assert_formula(implies_cond(&rc, eb));
                                }
                            }
                        }
                        val_syms.insert(*dst, ret_sym);
                    }
                }
                MirInst::RcMove { .. } => {}
                MirInst::Unsupported { reason, .. }
                    if reason == "non-exhaustive match fallthrough" =>
                {
                    obligations.push((
                        "exhaustive match check (fallthrough unreachable)".into(),
                        implies_cond(&rc, "false"),
                    ));
                    block_dead = true;
                    break;
                }
                other => {
                    return MirVerifyOutcome::Unsupported(format!(
                        "instruction {:?} outside M5 MIR subset",
                        other
                    ));
                }
            }
        }

        if block_dead {
            continue;
        }

        match &bb.term {
            MirTerminator::Jump { target, args } => {
                let tidx = bb_idx_map[target];
                if let Some(&li) = loop_by_hdr.get(&tidx)
                    && mf.loops[li].loop_blocks.contains(&bb.id)
                {
                    let lp = &mf.loops[li];
                    let post_loop_env = build_m5_loop_env(&slots, &lp.entry_var_map);
                    for (ii, inv) in lp.invariants.iter().enumerate() {
                        match encode_m5_contract(inv, &post_loop_env, None, None, ctx, &mut b)
                            .and_then(|v| v.as_bool().map(|s| s.to_string()))
                        {
                            Ok(ib) => obligations.push((
                                format!("loop invariant #{} preservation check", ii + 1),
                                implies_cond(&rc, &ib),
                            )),
                            Err(r) => return MirVerifyOutcome::Unsupported(r),
                        }
                    }
                    if let Some((islot, init_term)) = loop_for_idx_init.get(&li) {
                        if let Some(pv) = slots.get(islot)
                            && let Ok(pterm) = pv.as_int()
                        {
                            obligations.push((
                                "for-loop counter lower-bound preservation".into(),
                                implies_cond(&rc, &format!("(>= {} {})", pterm, init_term)),
                            ));
                        }
                    }
                    if let (Some(dec_e), Some(dec_h)) = (&lp.decreases, loop_dec_havoc.get(&li)) {
                        match encode_m5_contract(dec_e, &post_loop_env, None, None, ctx, &mut b)
                            .and_then(|v| v.as_int().map(|s| s.to_string()))
                        {
                            Ok(dp) => {
                                obligations.push((
                                    "loop decreases strictly decreasing check".into(),
                                    implies_cond(&rc, &format!("(< {} {})", dp, dec_h)),
                                ));
                            }
                            Err(r) => return MirVerifyOutcome::Unsupported(r),
                        }
                    }
                } else {
                    let eargs: Vec<M5Sym> = match args
                        .iter()
                        .map(|a| val_syms.get(a).cloned().ok_or("missing jump arg".to_string()))
                        .collect()
                    {
                        Ok(v) => v,
                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                    };
                    incoming.entry(tidx).or_default().push(InEdge {
                        cond: rc,
                        args: eargs,
                        slots,
                        tag_eq: cur_tag_eq,
                        tag_ne: cur_tag_ne,
                    });
                }
            }
            MirTerminator::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                let Some(cv) = val_syms.get(cond) else {
                    return MirVerifyOutcome::Unsupported("missing branch cond".into());
                };
                let cstr = match cv.as_bool() {
                    Ok(s) => s,
                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                };
                let tcond = b.bind_fresh("brt", "Bool", conjoin_cond(&rc, cstr));
                let econd = b.bind_fresh("bre", "Bool", conjoin_cond(&rc, &format!("(not {})", cstr)));
                let mut then_tag_eq = cur_tag_eq.clone();
                let then_tag_ne = cur_tag_ne.clone();
                let else_tag_eq = cur_tag_eq;
                let mut else_tag_ne = cur_tag_ne;
                if let Some((tag_s, vi)) = tag_eq_vals.get(cond) {
                    then_tag_eq.insert(tag_s.clone(), *vi);
                    else_tag_ne.entry(tag_s.clone()).or_default().insert(*vi);
                }
                let targs: Vec<M5Sym> = match then_args
                    .iter()
                    .map(|a| val_syms.get(a).cloned().ok_or("missing then arg".to_string()))
                    .collect()
                {
                    Ok(v) => v,
                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                };
                let eargs: Vec<M5Sym> = match else_args
                    .iter()
                    .map(|a| val_syms.get(a).cloned().ok_or("missing else arg".to_string()))
                    .collect()
                {
                    Ok(v) => v,
                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                };
                incoming
                    .entry(bb_idx_map[then_bb])
                    .or_default()
                    .push(InEdge {
                        cond: tcond,
                        args: targs,
                        slots: slots.clone(),
                        tag_eq: then_tag_eq,
                        tag_ne: then_tag_ne,
                    });
                incoming
                    .entry(bb_idx_map[else_bb])
                    .or_default()
                    .push(InEdge {
                        cond: econd,
                        args: eargs,
                        slots,
                        tag_eq: else_tag_eq,
                        tag_ne: else_tag_ne,
                    });
            }
            MirTerminator::Return(opt_v) => {
                let rv = match opt_v {
                    Some(v) => match val_syms.get(v).cloned() {
                        Some(sv) => Some(sv),
                        None => return MirVerifyOutcome::Unsupported("missing return value".into()),
                    },
                    None => None,
                };
                returns.push((rc, rv, slots));
            }
            MirTerminator::Unreachable => {}
        }
    }

    // Discharge all safety / invariant / bounds / decreases / precondition obligations first!
    for (clause, ob) in &obligations {
        match b.check_obligation(ob) {
            SmtOutcome::Proved => {}
            SmtOutcome::Counterexample(ce) => {
                return MirVerifyOutcome::Refuted {
                    clause: clause.clone(),
                    counterexample: clean_m5_model(ce),
                };
            }
            SmtOutcome::Unknown(reason) => {
                return MirVerifyOutcome::Unknown(format!("{} undetermined: {}", clause, reason));
            }
        }
    }

    // Check multiplication 64-bit bounds conservatively (`Unknown` if wrapping is possible, matching M3).
    for (clause, ob) in &mul_obligations {
        match b.check_obligation(ob) {
            SmtOutcome::Proved => {}
            SmtOutcome::Counterexample(_) => {
                return MirVerifyOutcome::Unknown(format!("{} may overflow 64-bit signed Int (Fail-Closed)", clause));
            }
            SmtOutcome::Unknown(reason) => {
                return MirVerifyOutcome::Unknown(format!("{} undetermined: {}", clause, reason));
            }
        }
    }

    // Verify return refinement predicates & `ensures` clauses on every return site (with `old(...)`
    // evaluating against `entry_env` and `inout` parameters evaluating against post-state `ret_slots`)!
    for (ret_rc, ret_opt, ret_slots) in &returns {
        if let (Some((_, ret_preds)), Some(rv)) = (&ret_resolved, ret_opt) {
            if !ret_enum_var_preds.is_empty() {
                if let M5Sym::Enum { tag, variants, .. } = rv {
                    for (vidx, vpreds) in &ret_enum_var_preds {
                        if let Some((_, ps)) = variants.get(*vidx) {
                            if let Some(p0) = ps.first() {
                                let vcond = conjoin_cond(ret_rc, &format!("(= {} {})", tag, vidx));
                                for vp in vpreds {
                                    let pred = match encode_m5_contract(
                                        vp,
                                        &BTreeMap::new(),
                                        None,
                                        Some(p0),
                                        ctx,
                                        &mut b,
                                    )
                                    .and_then(|v| v.as_bool().map(|s| s.to_string()))
                                    {
                                        Ok(p) => p,
                                        Err(r) => return MirVerifyOutcome::Unsupported(r),
                                    };
                                    let ob = implies_cond(&vcond, &pred);
                                    match b.check_obligation(&ob) {
                                        SmtOutcome::Proved => {}
                                        SmtOutcome::Counterexample(ce) => {
                                            return MirVerifyOutcome::Refuted {
                                                clause: format!(
                                                    "return enum payload refinement of `{}`",
                                                    decl.name
                                                ),
                                                counterexample: clean_m5_model(ce),
                                            };
                                        }
                                        SmtOutcome::Unknown(r) => {
                                            return MirVerifyOutcome::Unknown(format!(
                                                "return enum refinement undetermined: {}",
                                                r
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            for rp in ret_preds {
                let pred = match encode_m5_contract(rp, &BTreeMap::new(), None, Some(rv), ctx, &mut b)
                    .and_then(|v| v.as_bool().map(|s| s.to_string()))
                {
                    Ok(p) => p,
                    Err(r) => return MirVerifyOutcome::Unsupported(r),
                };
                let ob = implies_cond(ret_rc, &pred);
                match b.check_obligation(&ob) {
                    SmtOutcome::Proved => {}
                    SmtOutcome::Counterexample(ce) => {
                        return MirVerifyOutcome::Refuted {
                            clause: format!("return type refinement of `{}`", decl.name),
                            counterexample: clean_m5_model(ce),
                        };
                    }
                    SmtOutcome::Unknown(r) => {
                        return MirVerifyOutcome::Unknown(format!("return refinement undetermined: {}", r));
                    }
                }
            }
        }
        let mut post_env = entry_env.clone();
        for inp in &inout_params {
            if let Some(pv) = ret_slots.get(inp) {
                post_env.insert(inp.clone(), pv.clone());
            }
        }
        if let Some(rv) = ret_opt {
            post_env.insert("result".into(), rv.clone());
        }
        for ens in &decl.ensures {
            let pred = match encode_m5_contract(ens, &post_env, Some(&entry_env), None, ctx, &mut b)
                .and_then(|v| v.as_bool().map(|s| s.to_string()))
            {
                Ok(p) => p,
                Err(r) => return MirVerifyOutcome::Unsupported(r),
            };
            let ob = implies_cond(ret_rc, &pred);
            match b.check_obligation(&ob) {
                SmtOutcome::Proved => {}
                SmtOutcome::Counterexample(ce) => {
                    return MirVerifyOutcome::Refuted {
                        clause: format!("ensures clause of `{}`", decl.name),
                        counterexample: clean_m5_model(ce),
                    };
                }
                SmtOutcome::Unknown(r) => {
                    return MirVerifyOutcome::Unknown(format!("ensures undetermined: {}", r));
                }
            }
        }
    }

    MirVerifyOutcome::Proved
}

fn parse_smt_int_literal(s: &str) -> Option<i64> {
    let t = s.trim();
    if let Ok(v) = t.parse::<i64>() {
        return Some(v);
    }
    if let Some(inner) = t.strip_prefix("(- ").and_then(|r| r.strip_suffix(')')) {
        if let Ok(mag) = inner.trim().parse::<u64>() {
            if mag == (1u64 << 63) {
                return Some(i64::MIN);
            }
            if mag < (1u64 << 63) {
                return Some(-(mag as i64));
            }
        }
    }
    None
}

fn u64_norm_smt(term: &str, bits: u8, signed: bool) -> String {
    if bits == 64 && !signed {
        term.to_string()
    } else {
        format!("(mod {} 18446744073709551616)", term)
    }
}

fn encode_m5_bv64_binop(
    bv_op: &str,
    l: &str,
    r: &str,
    unsigned_out: bool,
    b: &mut M5SmtBuilder,
) -> String {
    let lbv = b.bv64_of(l);
    let rbv = b.bv64_of(r);
    let bv = b.bind_fresh("bv", "(_ BitVec 64)", format!("({} {} {})", bv_op, lbv, rbv));
    let expr = if unsigned_out {
        format!("(bv2nat {})", bv)
    } else {
        format!(
            "(ite (bvslt {} #x0000000000000000) (- (bv2nat {}) 18446744073709551616) (bv2nat {}))",
            bv, bv, bv
        )
    };
    let bvi = b.bind_fresh("bvi", "Int", expr);
    b.bv_terms.insert(bvi.clone(), bv);
    bvi
}

fn encode_m5_mir_binop(
    op: &str,
    lv: M5Sym,
    rv: M5Sym,
    rc: &str,
    b: &mut M5SmtBuilder,
    obligations: &mut Vec<(String, String)>,
    mul_obligations: &mut Vec<(String, String)>,
) -> Result<M5Sym, String> {
    match (lv, rv) {
        (
            M5Sym::Int {
                term: l,
                bits: lb,
                signed: ls,
            },
            M5Sym::Int {
                term: r,
                bits: rb,
                signed: rs,
            },
        ) => {
            let is_u64 = (lb == 64 && !ls) || (rb == 64 && !rs);
            match op {
            "Add" | "+" => {
                let expr = if is_u64 {
                    format!(
                        "(let ((__us (+ {} {}))) (ite (>= __us 18446744073709551616) (- __us 18446744073709551616) __us))",
                        l, r
                    )
                } else {
                    encode_wrap64_add(&l, &r)
                };
                let term = b.bind_fresh("add", "Int", expr);
                Ok(M5Sym::Int {
                    term,
                    bits: 64,
                    signed: !is_u64,
                })
            }
            "Sub" | "-" => {
                let expr = if is_u64 {
                    format!(
                        "(let ((__ud (- {} {}))) (ite (< __ud 0) (+ __ud 18446744073709551616) __ud))",
                        l, r
                    )
                } else {
                    encode_wrap64_sub(&l, &r)
                };
                let term = b.bind_fresh("sub", "Int", expr);
                Ok(M5Sym::Int {
                    term,
                    bits: 64,
                    signed: !is_u64,
                })
            }
            "Mul" | "*" => {
                let prod = b.bind_fresh("mul", "Int", format!("(* {} {})", l, r));
                let bound = if is_u64 {
                    format!("(and (<= 0 {}) (<= {} 18446744073709551615))", prod, prod)
                } else {
                    format!("(and (<= {} {}) (<= {} {}))", I64_MIN_SMT, prod, prod, I64_MAX_SMT)
                };
                mul_obligations.push((
                    "integer multiplication overflow check".into(),
                    implies_cond(rc, &bound),
                ));
                Ok(M5Sym::Int {
                    term: prod,
                    bits: 64,
                    signed: !is_u64,
                })
            }
            "Div" | "/" => {
                obligations.push((
                    "integer division safety check (rhs != 0 && !(INT_MIN / -1))".into(),
                    implies_cond(
                        rc,
                        &format!(
                            "(and (not (= {} 0)) (not (and (= {} {}) (= {} (- 1)))))",
                            r, l, I64_MIN_SMT, r
                        ),
                    ),
                ));
                Ok(M5Sym::Int {
                    term: encode_smt_tdiv(&l, &r),
                    bits: 64,
                    signed: true,
                })
            }
            "Mod" | "%" => {
                obligations.push((
                    "integer modulo safety check (rhs != 0)".into(),
                    implies_cond(rc, &format!("(not (= {} 0))", r)),
                ));
                Ok(M5Sym::Int {
                    term: encode_smt_tmod(&l, &r),
                    bits: 64,
                    signed: true,
                })
            }
            "UDiv" => {
                let lu = u64_norm_smt(&l, lb, ls);
                let ru = u64_norm_smt(&r, rb, rs);
                obligations.push((
                    "unsigned 64-bit division safety check (rhs != 0)".into(),
                    implies_cond(rc, &format!("(not (= {} 0))", ru)),
                ));
                let term = b.bind_fresh("udiv", "Int", format!("(div {} {})", lu, ru));
                Ok(M5Sym::Int {
                    term,
                    bits: 64,
                    signed: false,
                })
            }
            "UMod" => {
                let lu = u64_norm_smt(&l, lb, ls);
                let ru = u64_norm_smt(&r, rb, rs);
                obligations.push((
                    "unsigned 64-bit modulo safety check (rhs != 0)".into(),
                    implies_cond(rc, &format!("(not (= {} 0))", ru)),
                ));
                let term = b.bind_fresh("umod", "Int", format!("(mod {} {})", lu, ru));
                Ok(M5Sym::Int {
                    term,
                    bits: 64,
                    signed: false,
                })
            }
            "BitAnd" | "&" => {
                if l == r {
                    return Ok(M5Sym::Int {
                        term: l,
                        bits: 64,
                        signed: !is_u64,
                    });
                }
                if let Some(m) = parse_smt_int_literal(&r) {
                    if m == 0 {
                        return Ok(M5Sym::Int {
                            term: "0".into(),
                            bits: 64,
                            signed: !is_u64,
                        });
                    }
                    if m > 0 && m <= (1i64 << 60) && (m & (m + 1)) == 0 {
                        let term = b.bind_fresh("band", "Int", format!("(mod {} {})", l, m + 1));
                        return Ok(M5Sym::Int {
                            term,
                            bits: 64,
                            signed: !is_u64,
                        });
                    }
                }
                if let Some(m) = parse_smt_int_literal(&l) {
                    if m == 0 {
                        return Ok(M5Sym::Int {
                            term: "0".into(),
                            bits: 64,
                            signed: !is_u64,
                        });
                    }
                    if m > 0 && m <= (1i64 << 60) && (m & (m + 1)) == 0 {
                        let term = b.bind_fresh("band", "Int", format!("(mod {} {})", r, m + 1));
                        return Ok(M5Sym::Int {
                            term,
                            bits: 64,
                            signed: !is_u64,
                        });
                    }
                }
                b.uses_bv = true;
                let term = encode_m5_bv64_binop("bvand", &l, &r, is_u64, b);
                Ok(M5Sym::Int {
                    term,
                    bits: 64,
                    signed: !is_u64,
                })
            }
            "BitOr" | "|" => {
                if l == r || parse_smt_int_literal(&r) == Some(0) {
                    return Ok(M5Sym::Int {
                        term: l,
                        bits: 64,
                        signed: !is_u64,
                    });
                }
                if parse_smt_int_literal(&l) == Some(0) {
                    return Ok(M5Sym::Int {
                        term: r,
                        bits: 64,
                        signed: !is_u64,
                    });
                }
                b.uses_bv = true;
                let term = encode_m5_bv64_binop("bvor", &l, &r, is_u64, b);
                Ok(M5Sym::Int {
                    term,
                    bits: 64,
                    signed: !is_u64,
                })
            }
            "BitXor" | "^" => {
                if l == r {
                    return Ok(M5Sym::Int {
                        term: "0".into(),
                        bits: 64,
                        signed: !is_u64,
                    });
                }
                if parse_smt_int_literal(&r) == Some(0) {
                    return Ok(M5Sym::Int {
                        term: l,
                        bits: 64,
                        signed: !is_u64,
                    });
                }
                if parse_smt_int_literal(&l) == Some(0) {
                    return Ok(M5Sym::Int {
                        term: r,
                        bits: 64,
                        signed: !is_u64,
                    });
                }
                b.uses_bv = true;
                let term = encode_m5_bv64_binop("bvxor", &l, &r, is_u64, b);
                Ok(M5Sym::Int {
                    term,
                    bits: 64,
                    signed: !is_u64,
                })
            }
            "Shl" | "<<" | "Shr" | ">>" | "UShr" => {
                obligations.push((
                    "shift amount in bounds (0 <= rhs < 64)".into(),
                    implies_cond(rc, &format!("(and (<= 0 {}) (< {} 64))", r, r)),
                ));
                let is_unsigned_shift = op == "UShr" || (is_u64 && matches!(op, "Shl" | "<<"));
                if let Some(k) = parse_smt_int_literal(&r)
                    && (0..=60).contains(&k)
                {
                    if k == 0 {
                        let term = if op == "UShr" {
                            u64_norm_smt(&l, lb, ls)
                        } else {
                            l
                        };
                        return Ok(M5Sym::Int {
                            term,
                            bits: 64,
                            signed: !is_unsigned_shift,
                        });
                    }
                    let mult = 1i128 << k;
                    if matches!(op, "Shl" | "<<") {
                        let raw = format!("(mod (* {} {}) 18446744073709551616)", l, mult);
                        let expr = if is_unsigned_shift {
                            raw
                        } else {
                            format!(
                                "(let ((__sh {})) (ite (>= __sh 9223372036854775808) (- __sh 18446744073709551616) __sh))",
                                raw
                            )
                        };
                        let term = b.bind_fresh("shl", "Int", expr);
                        return Ok(M5Sym::Int {
                            term,
                            bits: 64,
                            signed: !is_unsigned_shift,
                        });
                    } else if op == "UShr" {
                        let lu = u64_norm_smt(&l, lb, ls);
                        let term = b.bind_fresh("ushr", "Int", format!("(div {} {})", lu, mult));
                        return Ok(M5Sym::Int {
                            term,
                            bits: 64,
                            signed: false,
                        });
                    } else {
                        // Signed arithmetic right shift is exact Euclidean floor division by 2^k!
                        let term = b.bind_fresh("ashr", "Int", format!("(div {} {})", l, mult));
                        return Ok(M5Sym::Int {
                            term,
                            bits: 64,
                            signed: true,
                        });
                    }
                }
                b.uses_bv = true;
                let bv_op = match op {
                    "Shl" | "<<" => "bvshl",
                    "UShr" => "bvlshr",
                    _ => "bvashr",
                };
                let term = encode_m5_bv64_binop(bv_op, &l, &r, is_unsigned_shift, b);
                Ok(M5Sym::Int {
                    term,
                    bits: 64,
                    signed: !is_unsigned_shift,
                })
            }
            "Eq" | "==" => Ok(M5Sym::Bool(format!("(= {} {})", l, r))),
            "Ne" | "!=" => Ok(M5Sym::Bool(format!("(not (= {} {}))", l, r))),
            "Lt" | "<" => Ok(M5Sym::Bool(format!("(< {} {})", l, r))),
            "Le" | "<=" => Ok(M5Sym::Bool(format!("(<= {} {})", l, r))),
            "Gt" | ">" => Ok(M5Sym::Bool(format!("(> {} {})", l, r))),
            "Ge" | ">=" => Ok(M5Sym::Bool(format!("(>= {} {})", l, r))),
            "ULt" | "ULe" | "UGt" | "UGe" => {
                let lu = u64_norm_smt(&l, lb, ls);
                let ru = u64_norm_smt(&r, rb, rs);
                let pred = match op {
                    "ULt" => "<",
                    "ULe" => "<=",
                    "UGt" => ">",
                    _ => ">=",
                };
                Ok(M5Sym::Bool(format!("({} {} {})", pred, lu, ru)))
            }
            _ => Err(format!("unsupported int MIR binop `{}`", op)),
            }
        }
        (M5Sym::Bool(l), M5Sym::Bool(r)) => match op {
            "And" | "&&" => Ok(M5Sym::Bool(format!("(and {} {})", l, r))),
            "Or" | "||" => Ok(M5Sym::Bool(format!("(or {} {})", l, r))),
            "Eq" | "==" => Ok(M5Sym::Bool(format!("(= {} {})", l, r))),
            "Ne" | "!=" => Ok(M5Sym::Bool(format!("(not (= {} {}))", l, r))),
            _ => Err(format!("unsupported bool MIR binop `{}`", op)),
        },
        (
            M5Sym::Float {
                term: l,
                is_f32: lf,
            },
            M5Sym::Float {
                term: r,
                is_f32: rf,
            },
        ) => {
            b.uses_fp = true;
            let (lt, rt, is_f32) = if lf == rf {
                (l, r, lf)
            } else if lf {
                (l, format!("((_ to_fp 8 24) RNE {})", r), true)
            } else {
                (format!("((_ to_fp 8 24) RNE {})", l), r, true)
            };
            match op {
                "Add" | "+" => Ok(M5Sym::Float {
                    term: format!("(fp.add RNE {} {})", lt, rt),
                    is_f32,
                }),
                "Sub" | "-" => Ok(M5Sym::Float {
                    term: format!("(fp.sub RNE {} {})", lt, rt),
                    is_f32,
                }),
                "Mul" | "*" => Ok(M5Sym::Float {
                    term: format!("(fp.mul RNE {} {})", lt, rt),
                    is_f32,
                }),
                "Div" | "/" => {
                    let zero = format_fp_const(0.0, is_f32)?;
                    obligations.push((
                        "floating-point division by zero / non-finite denominator check".into(),
                        implies_cond(
                            rc,
                            &format!(
                                "(and (not (fp.isNaN {})) (not (fp.isInfinite {})) (not (fp.eq {} {})))",
                                rt, rt, rt, zero
                            ),
                        ),
                    ));
                    Ok(M5Sym::Float {
                        term: format!("(fp.div RNE {} {})", lt, rt),
                        is_f32,
                    })
                }
                "Eq" | "==" => Ok(M5Sym::Bool(format!("(fp.eq {} {})", lt, rt))),
                "Ne" | "!=" => Ok(M5Sym::Bool(format!("(not (fp.eq {} {}))", lt, rt))),
                "Lt" | "<" => Ok(M5Sym::Bool(format!("(fp.lt {} {})", lt, rt))),
                "Le" | "<=" => Ok(M5Sym::Bool(format!("(fp.leq {} {})", lt, rt))),
                "Gt" | ">" => Ok(M5Sym::Bool(format!("(fp.gt {} {})", lt, rt))),
                "Ge" | ">=" => Ok(M5Sym::Bool(format!("(fp.geq {} {})", lt, rt))),
                _ => Err(format!("unsupported float MIR binop `{}`", op)),
            }
        }
        (a, c) => Err(format!(
            "mismatched MIR binop operands {:?} vs {:?}",
            a.shape(),
            c.shape()
        )),
    }
}
