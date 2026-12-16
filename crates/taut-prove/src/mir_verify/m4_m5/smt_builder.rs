use super::*;

pub(super) fn implies_cond(rc: &str, formula: &str) -> String {
    if rc == "true" {
        formula.to_string()
    } else {
        format!("(=> {} {})", rc, formula)
    }
}

pub(super) fn escape_smt_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\"\""),
            c if c.is_ascii() && (c as u32) >= 0x20 && (c as u32) <= 0x7E => out.push(c),
            c => {
                out.push_str(&format!("\\u{{{:x}}}", c as u32));
            }
        }
    }
    out.push('"');
    out
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum M5Shape {
    Int { bits: u8, signed: bool },
    Bool,
    Float64,
    Float32,
    Text,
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
    pub(super) fn smt_scalar_sort(&self) -> Option<(&'static str, SmtSort)> {
        match self {
            M5Shape::Int { .. } => Some(("Int", SmtSort::Int)),
            M5Shape::Bool => Some(("Bool", SmtSort::Bool)),
            M5Shape::Float64 => Some(("(_ FloatingPoint 11 53)", SmtSort::Float64)),
            M5Shape::Float32 => Some(("(_ FloatingPoint 8 24)", SmtSort::Float32)),
            M5Shape::Text => Some(("String", SmtSort::Text)),
            _ => None,
        }
    }

    pub(super) fn is_flat_scalar_record(&self) -> bool {
        match self {
            M5Shape::Record { fields, .. } => {
                !fields.is_empty() && fields.values().all(|f| f.smt_scalar_sort().is_some())
            }
            _ => false,
        }
    }

    pub(super) fn int_bounds_smt(&self) -> Option<(&'static str, &'static str)> {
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
pub(super) enum M5ListStorage {
    Scalar(String),
    RecordFields {
        record_name: String,
        field_arrs: BTreeMap<String, (M5Shape, String)>,
    },
}

#[derive(Debug, Clone)]
pub(super) enum M5Sym {
    Int { term: String, bits: u8, signed: bool },
    Bool(String),
    Float { term: String, is_f32: bool },
    Text(String),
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
    pub(super) fn shape(&self) -> M5Shape {
        match self {
            M5Sym::Int { bits, signed, .. } => M5Shape::Int {
                bits: *bits,
                signed: *signed,
            },
            M5Sym::Bool(_) => M5Shape::Bool,
            M5Sym::Float { is_f32: true, .. } => M5Shape::Float32,
            M5Sym::Float { is_f32: false, .. } => M5Shape::Float64,
            M5Sym::Text(_) => M5Shape::Text,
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

    pub(super) fn as_int(&self) -> Result<&str, String> {
        match self {
            M5Sym::Int { term, .. } => Ok(term.as_str()),
            other => Err(format!("expected Int symbolic value, got {:?}", other.shape())),
        }
    }

    pub(super) fn as_bool(&self) -> Result<&str, String> {
        match self {
            M5Sym::Bool(t) => Ok(t.as_str()),
            other => Err(format!("expected Bool symbolic value, got {:?}", other.shape())),
        }
    }
}

pub(in crate::mir_verify) struct M5Ctx<'a> {
    pub(in crate::mir_verify) decl_map: &'a BTreeMap<String, &'a FnDecl>,
    pub(in crate::mir_verify) type_aliases: &'a BTreeMap<String, &'a TypeAliasDecl>,
    pub(in crate::mir_verify) records: &'a BTreeMap<String, &'a RecordDecl>,
    pub(in crate::mir_verify) enums: &'a BTreeMap<String, &'a EnumDecl>,
    pub(in crate::mir_verify) bitfields: &'a BTreeMap<String, taut_syntax::layout::BitfieldLayout>,
    pub(in crate::mir_verify) consts: &'a BTreeMap<String, &'a ConstDecl>,
}

pub(super) struct M5SmtBuilder {
    pub(super) decls: Vec<String>,
    pub(super) vars: BTreeMap<String, SmtSort>,
    pub(super) assertions: Vec<String>,
    pub(super) next_id: usize,
    pub(super) uses_fp: bool,
    pub(super) uses_array: bool,
    pub(super) uses_bv: bool,
    pub(super) uses_str: bool,
    pub(super) uses_quantifiers: bool,
    pub(super) uses_nia: bool,
    /// Maps an `Int` SSA term produced by a BV64 op back to its underlying `(_ BitVec 64)` symbol
    /// so chained bitwise ops stay in pure BV64 without redundant `int2bv(bv2nat(...))` round-trips.
    pub(super) bv_terms: BTreeMap<String, String>,
    /// Sound over-approximation bitmask (`< 2^63`) for provably non-negative `Int` SSA terms:
    /// whenever `nonneg_bit_masks[t] == m`, `0 <= t <= m < 2^63` and `(t & !m) == 0`.
    /// Lets disjoint bitfield packs/updates stay in pure LIA (`+`/`*`/`mod`/`div`) instead of
    /// mixed `int2bv`/`bvor`/`bv2nat` queries that blow up Z3 4.8.12 rlimit on `bf_all_sym_ok`.
    pub(super) nonneg_bit_masks: BTreeMap<String, u64>,
}

impl M5SmtBuilder {
    pub(super) fn new() -> Self {
        Self {
            decls: Vec::new(),
            vars: BTreeMap::new(),
            assertions: Vec::new(),
            next_id: 0,
            uses_fp: false,
            uses_array: false,
            uses_bv: false,
            uses_str: false,
            uses_quantifiers: false,
            uses_nia: false,
            bv_terms: BTreeMap::new(),
            nonneg_bit_masks: BTreeMap::new(),
        }
    }

    pub(super) fn bit_mask_of(&self, int_term: &str) -> Option<u64> {
        if let Some(&m) = self.nonneg_bit_masks.get(int_term) {
            return Some(m);
        }
        if let Some(k) = parse_smt_int_literal(int_term)
            && k >= 0
        {
            return Some(k as u64);
        }
        None
    }

    pub(super) fn bv64_of(&self, int_term: &str) -> String {
        if let Some(bv) = self.bv_terms.get(int_term) {
            return bv.clone();
        }
        if let Some(k) = parse_smt_int_literal(int_term) {
            return format!("#x{:016x}", k as u64);
        }
        format!("((_ int2bv 64) {})", int_term)
    }

    pub(super) fn fresh(&mut self, prefix: &str) -> String {
        let id = self.next_id;
        self.next_id += 1;
        format!("__m5_{}_{}", prefix, id)
    }

    pub(super) fn decl_const(&mut self, name: String, smt_ty: &str, sort: Option<SmtSort>) -> String {
        self.decls.push(format!("(declare-const {} {})", name, smt_ty));
        if let Some(s) = sort {
            self.vars.insert(name.clone(), s);
        }
        name
    }

    pub(super) fn assert_formula(&mut self, f: String) {
        self.assertions.push(f);
    }

    pub(super) fn declare_shape(&mut self, prefix: &str, shape: &M5Shape, record_in_vars: bool) -> Result<M5Sym, String> {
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
            M5Shape::Text => {
                self.uses_str = true;
                let sym = self.decl_const(
                    prefix.to_string(),
                    "String",
                    if record_in_vars { Some(SmtSort::Text) } else { None },
                );
                Ok(M5Sym::Text(sym))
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

    pub(super) fn bind_fresh(&mut self, prefix: &str, smt_ty: &str, expr: String) -> String {
        let name = self.fresh(prefix);
        self.decl_const(name.clone(), smt_ty, None);
        self.assert_formula(format!("(= {} {})", name, expr));
        name
    }

    pub(super) fn merge_sym(&mut self, cond: &str, t: &M5Sym, e: &M5Sym) -> Result<M5Sym, String> {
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
                if let (Some(ml), Some(mr)) = (self.bit_mask_of(lt), self.bit_mask_of(rt)) {
                    self.nonneg_bit_masks.insert(term.clone(), ml | mr);
                }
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
            (M5Sym::Text(lt), M5Sym::Text(rt)) => {
                self.uses_str = true;
                if lt == rt {
                    return Ok(M5Sym::Text(lt.clone()));
                }
                let term = self.bind_fresh("phi", "String", format!("(ite {} {} {})", cond, lt, rt));
                Ok(M5Sym::Text(term))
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
                let lt_const = lt.parse::<usize>().ok();
                let rt_const = rt.parse::<usize>().ok();
                let mut merged_vs = Vec::with_capacity(lvs.len());
                for (vi, ((vn, lps), (_, rps))) in lvs.iter().zip(rvs.iter()).enumerate() {
                    let mut mps = Vec::with_capacity(lps.len());
                    for (lp, rp) in lps.iter().zip(rps.iter()) {
                        if lp.shape() != rp.shape() {
                            if lt_const.is_some_and(|c| c != vi) {
                                mps.push(rp.clone());
                                continue;
                            }
                            if rt_const.is_some_and(|c| c != vi) {
                                mps.push(lp.clone());
                                continue;
                            }
                        }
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

    pub(super) fn check_obligation(&self, obligation: &str) -> SmtOutcome {
        let mut script = String::with_capacity(2048);
        let logic = if self.uses_bv || self.uses_str || self.uses_quantifiers {
            "ALL"
        } else {
            match (self.uses_fp, self.uses_array) {
                (true, true) => "ALL",
                (true, false) => "QF_FP",
                (false, true) => {
                    if self.uses_nia {
                        "ALL"
                    } else {
                        "QF_AUFLIA"
                    }
                }
                (false, false) => {
                    if self.uses_nia {
                        "QF_NIA"
                    } else {
                        "QF_LIA"
                    }
                }
            }
        };
        script.push_str(&format!("(set-logic {})\n", logic));
        // Mixed BV+LIA bitfield obligations (e.g. 3-field symbolic `bf_all_sym_ok`) can approach
        // 4M Z3 rlimit steps across Z3 4.8.12 / 4.13+ under parallel CI load; 12M stays fast
        // (<200ms) while eliminating flaky `z3 returned unknown` timeouts.
        script.push_str("(set-option :rlimit 12000000)\n");
        script.push_str(&format!(
            "(set-option :smt.random_seed {})\n",
            crate::smt::effective_smt_random_seed()
        ));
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

