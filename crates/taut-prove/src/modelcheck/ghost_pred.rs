//! Mathematical-ℤ (`D-08`) AST evaluator for `ghost pure fn` invariants and witnesses
//! in `@verify.model_check(...)`.
//!
//! Why this exists:
//! - Production `init`, `events`, and `step` run in `taut-mir` with exact 64-bit checked
//!   arithmetic (`MirValue::Int(i64)`).
//! - `ghost pure fn` functions are erased to 0 bytes / 0 symbols in `taut-lower` and are
//!   deliberately NOT lowered into runtime MIR.
//! - Per `D-08`, `ghost pure fn` specification predicates (`invariants`, `witnesses`, and
//!   any pure helpers they invoke) evaluate in mathematical integers (`i128`, never falsely
//!   trapping at 64-bit `i64::MAX`/`i64::MIN` boundaries) while failing closed on division
//!   by zero, non-termination, or unsupported side-effecting operations.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use taut_mir::MirValue;
use taut_syntax::*;

const MAX_CALL_DEPTH: usize = 256;
const MAX_LOOP_ITERS: usize = 100_000;
const MAX_TOTAL_STEPS: usize = 1_000_000;

fn checked_index(idx: i128, len: usize, what: &str) -> Result<usize, String> {
    let u = usize::try_from(idx).map_err(|_| {
        format!(
            "{} index {} out of bounds (len={}) in ghost predicate",
            what, idx, len
        )
    })?;
    if u >= len {
        return Err(format!(
            "{} index {} out of bounds (len={}) in ghost predicate",
            what, idx, len
        ));
    }
    Ok(u)
}

fn ghost_val_eq(a: &GhostVal, b: &GhostVal) -> bool {
    match (a, b) {
        (GhostVal::Unit, GhostVal::Unit) => true,
        (GhostVal::Bool(x), GhostVal::Bool(y)) => x == y,
        (GhostVal::Int(x), GhostVal::Int(y)) => x == y,
        (GhostVal::Float(x), GhostVal::Float(y)) => x == y,
        (GhostVal::Text(x), GhostVal::Text(y)) => x == y,
        (GhostVal::Bytes(x), GhostVal::Bytes(y)) => x == y,
        (GhostVal::Tuple(xs), GhostVal::Tuple(ys)) | (GhostVal::List(xs), GhostVal::List(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(x, y)| ghost_val_eq(x, y))
        }
        (GhostVal::Set(xs), GhostVal::Set(ys)) => xs == ys,
        (GhostVal::Map(xs), GhostVal::Map(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .all(|(k, v)| ys.get(k).is_some_and(|yv| ghost_val_eq(v, yv)))
        }
        (
            GhostVal::Enum {
                enum_name: ea,
                variant: va,
                fields: fa,
            },
            GhostVal::Enum {
                enum_name: eb,
                variant: vb,
                fields: fb,
            },
        ) => {
            (ea.is_empty() || eb.is_empty() || ea == eb)
                && va == vb
                && fa.len() == fb.len()
                && fa.iter().zip(fb.iter()).all(|(x, y)| ghost_val_eq(x, y))
        }
        (
            GhostVal::Record {
                name: na,
                fields: fa,
            },
            GhostVal::Record {
                name: nb,
                fields: fb,
            },
        ) => {
            na == nb
                && fa.len() == fb.len()
                && fa
                    .iter()
                    .all(|(k, v)| fb.get(k).is_some_and(|yv| ghost_val_eq(v, yv)))
        }
        _ => false,
    }
}

/// Lexically-scoped variable environment stack so mutations inside `if`/`match`/blocks
/// propagate to enclosing bindings while inner shadowed `let`/`var` bindings stay local.
#[derive(Debug, Clone)]
struct EnvStack {
    scopes: Vec<BTreeMap<String, GhostVal>>,
}

impl EnvStack {
    fn new() -> Self {
        Self {
            scopes: vec![BTreeMap::new()],
        }
    }

    fn push_scope(&mut self) {
        self.scopes.push(BTreeMap::new());
    }

    fn pop_scope(&mut self) {
        if self.scopes.len() > 1 {
            self.scopes.pop();
        }
    }

    fn define(&mut self, name: String, val: GhostVal) {
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name, val);
        }
    }

    fn get(&self, name: &str) -> Option<&GhostVal> {
        for scope in self.scopes.iter().rev() {
            if let Some(v) = scope.get(name) {
                return Some(v);
            }
        }
        None
    }

    fn contains_key(&self, name: &str) -> bool {
        self.get(name).is_some()
    }

    fn get_mut(&mut self, name: &str) -> Option<&mut GhostVal> {
        for scope in self.scopes.iter_mut().rev() {
            if let Some(v) = scope.get_mut(name) {
                return Some(v);
            }
        }
        None
    }

    fn assign(&mut self, name: &str, val: GhostVal) -> bool {
        for scope in self.scopes.iter_mut().rev() {
            if let Some(slot) = scope.get_mut(name) {
                *slot = val;
                return true;
            }
        }
        false
    }
}

macro_rules! eval_val {
    ($e:expr) => {
        match $e? {
            ControlFlow::Val(v) => v,
            cf => return Ok(cf),
        }
    };
}

#[derive(Debug, Clone)]
enum GhostVal {
    Int(i128),
    Bool(bool),
    Float(f64),
    Text(String),
    Record {
        name: String,
        fields: BTreeMap<String, GhostVal>,
    },
    Enum {
        enum_name: String,
        variant: String,
        fields: Vec<GhostVal>,
    },
    Tuple(Vec<GhostVal>),
    List(Vec<GhostVal>),
    Map(BTreeMap<GhostVal, GhostVal>),
    Set(BTreeSet<GhostVal>),
    Bytes(Vec<u8>),
    Unit,
}

impl GhostVal {
    fn tag_rank(&self) -> u8 {
        match self {
            GhostVal::Unit => 0,
            GhostVal::Bool(_) => 1,
            GhostVal::Int(_) => 2,
            GhostVal::Float(_) => 3,
            GhostVal::Text(_) => 4,
            GhostVal::Tuple(_) => 5,
            GhostVal::List(_) => 6,
            GhostVal::Set(_) => 7,
            GhostVal::Map(_) => 8,
            GhostVal::Enum { .. } => 9,
            GhostVal::Record { .. } => 10,
            GhostVal::Bytes(_) => 11,
        }
    }

    fn as_int(&self) -> Result<i128, String> {
        match self {
            GhostVal::Int(n) => Ok(*n),
            GhostVal::Bool(b) => Ok(if *b { 1 } else { 0 }),
            other => Err(format!("expected Int in ghost predicate, got {:?}", other)),
        }
    }

    fn as_bool(&self) -> Result<bool, String> {
        match self {
            GhostVal::Bool(b) => Ok(*b),
            other => Err(format!("expected Bool in ghost predicate, got {:?}", other)),
        }
    }

    fn to_mir_value(&self) -> Result<MirValue, String> {
        Ok(match self {
            GhostVal::Bool(b) => MirValue::Bool(*b),
            GhostVal::Int(n) => {
                let i = i64::try_from(*n).map_err(|_| {
                    format!(
                        "ghost predicate integer `{}` exceeds i64 range when converted to MirValue",
                        n
                    )
                })?;
                MirValue::Int(i)
            }
            GhostVal::Float(x) => MirValue::Float(*x),
            GhostVal::Text(s) => MirValue::Text(s.clone()),
            GhostVal::Unit => MirValue::Unit,
            GhostVal::Bytes(b) => MirValue::Bytes(b.clone()),
            GhostVal::Tuple(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(x.to_mir_value()?);
                }
                MirValue::Tuple(out)
            }
            GhostVal::List(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(x.to_mir_value()?);
                }
                MirValue::List(out)
            }
            GhostVal::Record { name, fields } => {
                let mut out = BTreeMap::new();
                for (k, v) in fields {
                    out.insert(k.clone(), v.to_mir_value()?);
                }
                MirValue::Record {
                    name: name.clone(),
                    fields: out,
                }
            }
            GhostVal::Enum {
                enum_name,
                variant,
                fields,
            } => {
                let mut out = Vec::with_capacity(fields.len());
                for f in fields {
                    out.push(f.to_mir_value()?);
                }
                MirValue::Enum {
                    enum_name: enum_name.clone(),
                    variant: variant.clone(),
                    fields: out,
                }
            }
            GhostVal::Map(m) => {
                let mut out = BTreeMap::new();
                for (k, v) in m {
                    out.insert(k.to_mir_value()?, v.to_mir_value()?);
                }
                MirValue::Map(out)
            }
            GhostVal::Set(s) => {
                let mut out = BTreeSet::new();
                for v in s {
                    out.insert(v.to_mir_value()?);
                }
                MirValue::Set(out)
            }
        })
    }
}

impl PartialEq for GhostVal {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}
impl Eq for GhostVal {}
impl PartialOrd for GhostVal {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for GhostVal {
    fn cmp(&self, other: &Self) -> Ordering {
        let ord = self.tag_rank().cmp(&other.tag_rank());
        if ord != Ordering::Equal {
            return ord;
        }
        match (self, other) {
            (GhostVal::Unit, GhostVal::Unit) => Ordering::Equal,
            (GhostVal::Bool(a), GhostVal::Bool(b)) => a.cmp(b),
            (GhostVal::Int(a), GhostVal::Int(b)) => a.cmp(b),
            (GhostVal::Float(a), GhostVal::Float(b)) => a.total_cmp(b),
            (GhostVal::Text(a), GhostVal::Text(b)) => a.cmp(b),
            (GhostVal::Bytes(a), GhostVal::Bytes(b)) => a.cmp(b),
            (GhostVal::Tuple(a), GhostVal::Tuple(b)) | (GhostVal::List(a), GhostVal::List(b)) => {
                a.cmp(b)
            }
            (GhostVal::Set(a), GhostVal::Set(b)) => a.cmp(b),
            (GhostVal::Map(a), GhostVal::Map(b)) => a.cmp(b),
            (
                GhostVal::Enum {
                    enum_name: ea,
                    variant: va,
                    fields: fa,
                },
                GhostVal::Enum {
                    enum_name: eb,
                    variant: vb,
                    fields: fb,
                },
            ) => {
                // Compare by variant + payload (also tolerant if one side has empty enum_name)
                let ev_ord = if ea.is_empty() || eb.is_empty() {
                    Ordering::Equal
                } else {
                    ea.cmp(eb)
                };
                ev_ord.then_with(|| va.cmp(vb)).then_with(|| fa.cmp(fb))
            }
            (
                GhostVal::Record {
                    name: na,
                    fields: fa,
                },
                GhostVal::Record {
                    name: nb,
                    fields: fb,
                },
            ) => na.cmp(nb).then_with(|| fa.cmp(fb)),
            _ => Ordering::Equal,
        }
    }
}

enum ControlFlow {
    Val(GhostVal),
    Return(GhostVal),
    Break,
    Continue,
}

/// Program-level environment for evaluating `ghost pure fn` model-check predicates
/// (invariants and witnesses) in mathematical ℤ (`i128`).
pub(super) struct GhostPredEnv {
    fns: BTreeMap<String, FnDecl>,
    /// `(TypeName, method_name) -> qualified key in `fns``
    methods: BTreeMap<(String, String), String>,
    /// `EnumName -> (variant_name -> discriminant)`
    enum_discriminants: BTreeMap<String, BTreeMap<String, i128>>,
    /// Unqualified variant name -> unique `(enum_name, arity)` when unambiguous
    variant_lookup: BTreeMap<String, Vec<(String, usize)>>,
    /// `@distinct` type names (so `T.from(x)` / `T.new(x)` / `.raw()` are transparent)
    distinct_types: BTreeSet<String>,
    /// Type aliases (both transparent and `@distinct`) for recursive unsigned-width resolution.
    aliases: BTreeMap<String, (Vec<String>, TypeExpr)>,
    /// Record declarations for recursive field-type lifting (`List[UInt64]`, nested records, etc.).
    records: BTreeMap<String, RecordDecl>,
    /// Enum declarations for recursive payload-type lifting (`Option[UInt64]`, user enums, etc.).
    enums: BTreeMap<String, EnumDecl>,
    /// Top-level `const` declarations
    consts: BTreeMap<String, Expr>,
}

impl GhostPredEnv {
    pub(super) fn from_program(program: &Program) -> Self {
        let mut aliases: BTreeMap<String, (Vec<String>, TypeExpr)> = BTreeMap::new();
        let mut distinct_types: BTreeSet<String> = BTreeSet::new();
        for item in &program.items {
            if let Item::TypeAlias(ta) = item {
                aliases.insert(ta.name.clone(), (ta.type_params.clone(), ta.base.clone()));
                if ta.is_distinct {
                    distinct_types.insert(ta.name.clone());
                }
            }
        }

        let mut fns = BTreeMap::new();
        let mut methods = BTreeMap::new();
        let mut enum_discriminants: BTreeMap<String, BTreeMap<String, i128>> = BTreeMap::new();
        let mut variant_lookup: BTreeMap<String, Vec<(String, usize)>> = BTreeMap::new();
        let mut records = BTreeMap::new();
        let mut enums = BTreeMap::new();
        let mut consts = BTreeMap::new();

        for item in &program.items {
            match item {
                Item::Fn(f) => {
                    fns.insert(f.name.clone(), f.clone());
                }
                Item::Impl(imp) => {
                    let tname = imp.target_ty.display_name();
                    for m in &imp.methods {
                        let qname = format!("{}.{}", tname, m.name);
                        methods.insert((tname.clone(), m.name.clone()), qname.clone());
                        fns.insert(qname, m.clone());
                    }
                }
                Item::Record(r) => {
                    records.insert(r.name.clone(), r.clone());
                }
                Item::Enum(en) => {
                    enums.insert(en.name.clone(), en.clone());
                    let mut disc_map = BTreeMap::new();
                    let mut next_disc: i128 = 0;
                    for v in &en.variants {
                        let d = v.discriminant.map(|x| x as i128).unwrap_or(next_disc);
                        disc_map.insert(v.name.clone(), d);
                        next_disc = d.saturating_add(1);
                        variant_lookup
                            .entry(v.name.clone())
                            .or_default()
                            .push((en.name.clone(), v.fields.len()));
                    }
                    enum_discriminants.insert(en.name.clone(), disc_map);
                }
                Item::Const(c) => {
                    consts.insert(c.name.clone(), c.value.clone());
                }
                _ => {}
            }
        }

        Self {
            fns,
            methods,
            enum_discriminants,
            variant_lookup,
            distinct_types,
            aliases,
            records,
            enums,
            consts,
        }
    }

    pub(super) fn is_ghost_fn(&self, fn_name: &str) -> bool {
        self.fns.get(fn_name).is_some_and(|f| f.is_ghost)
    }

    /// Validates an invariant or witness predicate that may be either a lowered MIR `pure fn`
    /// OR a 0-byte erased `ghost pure fn` (evaluated in mathematical ℤ).
    pub(super) fn check_pred_ready(
        &self,
        mir: &taut_mir::MirProgram,
        fn_meta: &BTreeMap<String, (bool, usize, Span)>,
        fn_name: &str,
        allowed_arities: &[usize],
        fallback_span: Span,
        role: &str,
    ) -> Result<(usize, Span), (Span, String)> {
        let (is_pure, arity, span) = fn_meta.get(fn_name).copied().ok_or_else(|| {
            (
                fallback_span,
                format!("`@verify.model_check` {} function `{}` not found", role, fn_name),
            )
        })?;
        if !is_pure {
            return Err((
                span,
                format!(
                    "`@verify.model_check` {} function `{}` must be declared `pure fn`",
                    role, fn_name
                ),
            ));
        }
        if !allowed_arities.contains(&arity) {
            return Err((
                span,
                format!(
                    "`@verify.model_check` {} function `{}` has {} param(s), expected one of {:?}",
                    role, fn_name, arity, allowed_arities
                ),
            ));
        }
        if let Some(f) = self.fns.get(fn_name)
            && f.is_ghost
        {
            if !f.type_params.is_empty() {
                return Err((
                    span,
                    format!(
                        "`@verify.model_check` ghost {} function `{}` cannot be generic",
                        role, fn_name
                    ),
                ));
            }
            return Ok((arity, span));
        }
        let mf = mir
            .functions
            .iter()
            .find(|f| f.name == fn_name)
            .ok_or_else(|| {
                (
                    span,
                    format!(
                        "`@verify.model_check` {} function `{}` was not lowered to MIR (generic function unsupported)",
                        role, fn_name
                    ),
                )
            })?;
        if let Err(errs) = taut_mir::verify_mir_fn(mf) {
            let joined = errs
                .into_iter()
                .map(|e| e.message)
                .collect::<Vec<_>>()
                .join("; ");
            return Err((
                span,
                format!("MIR IR verification failed for `{}`: {}", fn_name, joined),
            ));
        }
        Ok((arity, span))
    }

    /// Evaluates a model-check invariant or witness predicate:
    /// - If `fn_name` is a `ghost pure fn`, runs in exact mathematical ℤ (`i128`).
    /// - Otherwise delegates directly to `taut_mir::eval_mir_fn`.
    pub(super) fn eval_pred(
        &self,
        mir: &taut_mir::MirProgram,
        fn_name: &str,
        args: &[MirValue],
    ) -> Result<MirValue, String> {
        if self.is_ghost_fn(fn_name) {
            let param_tys: Vec<Option<TypeExpr>> = self
                .fns
                .get(fn_name)
                .map(|f| f.params.iter().map(|p| Some(p.ty.clone())).collect())
                .unwrap_or_default();
            let empty_subst = BTreeMap::new();
            let mut g_args = Vec::with_capacity(args.len());
            for (i, v) in args.iter().enumerate() {
                let pty = param_tys.get(i).and_then(|o| o.as_ref());
                g_args.push(self.from_mir_val_typed(v, pty, &empty_subst)?);
            }
            let mut steps = 0usize;
            let res = self.eval_fn_call(fn_name, &g_args, 0, &mut steps)?;
            res.to_mir_value()
        } else {
            taut_mir::eval_mir_fn(mir, fn_name, args)
        }
    }

    fn subst_type_expr(&self, ty: &TypeExpr, subst: &BTreeMap<String, TypeExpr>) -> TypeExpr {
        if subst.is_empty() {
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
                    && let Some(rep) = subst.get(name)
                {
                    return rep.clone();
                }
                TypeExpr::Named {
                    name: name.clone(),
                    version: version.clone(),
                    args: args.iter().map(|a| self.subst_type_expr(a, subst)).collect(),
                    span: *span,
                }
            }
            TypeExpr::Tuple(elems, span) => TypeExpr::Tuple(
                elems.iter().map(|e| self.subst_type_expr(e, subst)).collect(),
                *span,
            ),
            TypeExpr::Array { elem, len, span } => TypeExpr::Array {
                elem: Box::new(self.subst_type_expr(elem, subst)),
                len: *len,
                span: *span,
            },
            other => other.clone(),
        }
    }

    fn resolve_type(
        &self,
        ty: &TypeExpr,
        subst: &BTreeMap<String, TypeExpr>,
    ) -> Result<TypeExpr, String> {
        let mut cur = self.subst_type_expr(ty, subst);
        for _ in 0..16 {
            if let TypeExpr::Named { name, args, .. } = &cur
                && let Some((tps, base)) = self.aliases.get(name)
            {
                if tps.len() == args.len() {
                    let alias_subst: BTreeMap<String, TypeExpr> =
                        tps.iter().cloned().zip(args.iter().cloned()).collect();
                    cur = self.subst_type_expr(base, &alias_subst);
                    continue;
                }
            }
            return Ok(cur);
        }
        if let TypeExpr::Named { name, .. } = &cur
            && self.aliases.contains_key(name)
        {
            return Err(format!(
                "type alias resolution depth exceeded 16 hops for `{}` in ghost predicate",
                name
            ));
        }
        Ok(cur)
    }

    fn unsigned_bits(&self, ty: &TypeExpr) -> Option<u32> {
        if let TypeExpr::Named { name, args, .. } = ty
            && args.is_empty()
        {
            return match name.as_str() {
                "UInt64" | "USize" => Some(64),
                "UInt32" => Some(32),
                "UInt16" => Some(16),
                "UInt8" | "Byte" => Some(8),
                _ => None,
            };
        }
        None
    }

    fn from_mir_val_typed(
        &self,
        v: &MirValue,
        ty: Option<&TypeExpr>,
        subst: &BTreeMap<String, TypeExpr>,
    ) -> Result<GhostVal, String> {
        let resolved = match ty {
            Some(t) => Some(self.resolve_type(t, subst)?),
            None => None,
        };
        let empty = BTreeMap::new();
        Ok(match v {
            MirValue::Int(n) => {
                let bits = resolved.as_ref().and_then(|t| self.unsigned_bits(t));
                match bits {
                    Some(64) => GhostVal::Int((*n as u64) as i128),
                    Some(32) => GhostVal::Int((*n as u32) as i128),
                    Some(16) => GhostVal::Int((*n as u16) as i128),
                    Some(8) => GhostVal::Int((*n as u8) as i128),
                    _ => GhostVal::Int(*n as i128),
                }
            }
            MirValue::Bool(b) => GhostVal::Bool(*b),
            MirValue::Float(x) => GhostVal::Float(*x),
            MirValue::Text(s) => GhostVal::Text(s.clone()),
            MirValue::Unit => GhostVal::Unit,
            MirValue::Bytes(b) => GhostVal::Bytes(b.clone()),
            MirValue::BytesSlice { data, start, len } => {
                let end = start.saturating_add(*len).min(data.len());
                let slice = if *start <= end {
                    data[*start..end].to_vec()
                } else {
                    Vec::new()
                };
                GhostVal::Bytes(slice)
            }
            MirValue::Tuple(xs) => {
                let elem_tys = match &resolved {
                    Some(TypeExpr::Tuple(ts, _)) => Some(ts.as_slice()),
                    _ => None,
                };
                let mut out = Vec::with_capacity(xs.len());
                for (i, x) in xs.iter().enumerate() {
                    let ety = elem_tys.and_then(|ts| ts.get(i));
                    out.push(self.from_mir_val_typed(x, ety, &empty)?);
                }
                GhostVal::Tuple(out)
            }
            MirValue::List(xs) => {
                let elem_ty = match &resolved {
                    Some(TypeExpr::Named { name, args, .. })
                        if (name == "List" || name == "Slice" || name == "GhostSeq")
                            && args.len() == 1 =>
                    {
                        Some(&args[0])
                    }
                    Some(TypeExpr::Array { elem, .. }) => Some(elem.as_ref()),
                    _ => None,
                };
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.from_mir_val_typed(x, elem_ty, &empty)?);
                }
                GhostVal::List(out)
            }
            MirValue::Record { name, fields } => {
                let (rec_name, rec_args) = match &resolved {
                    Some(TypeExpr::Named {
                        name: tn, args, ..
                    }) => (
                        if self.records.contains_key(tn) {
                            tn.as_str()
                        } else {
                            name.as_str()
                        },
                        args.as_slice(),
                    ),
                    _ => (name.as_str(), &[][..]),
                };
                let rec_decl = self.records.get(rec_name).or_else(|| self.records.get(name));
                let rec_subst: BTreeMap<String, TypeExpr> = rec_decl
                    .map(|r| {
                        r.type_params
                            .iter()
                            .cloned()
                            .zip(rec_args.iter().cloned())
                            .collect()
                    })
                    .unwrap_or_default();
                let mut gfields = BTreeMap::new();
                for (k, fv) in fields {
                    let fty = rec_decl
                        .and_then(|r| r.fields.iter().find(|f| &f.name == k))
                        .map(|f| &f.ty);
                    gfields.insert(k.clone(), self.from_mir_val_typed(fv, fty, &rec_subst)?);
                }
                GhostVal::Record {
                    name: name.clone(),
                    fields: gfields,
                }
            }
            MirValue::Enum {
                enum_name,
                variant,
                fields,
            } => {
                let (en_name, en_args) = match &resolved {
                    Some(TypeExpr::Named {
                        name: tn, args, ..
                    }) => (tn.as_str(), args.as_slice()),
                    _ => (enum_name.as_str(), &[][..]),
                };
                let mut lifted_fields = Vec::with_capacity(fields.len());
                if en_name == "Option" && variant == "Some" {
                    for (i, fv) in fields.iter().enumerate() {
                        let fty = if i == 0 { en_args.first() } else { None };
                        lifted_fields.push(self.from_mir_val_typed(fv, fty, &empty)?);
                    }
                } else if en_name == "Result" && (variant == "Ok" || variant == "Err") {
                    let payload_ty = if variant == "Ok" {
                        en_args.first()
                    } else {
                        en_args.get(1)
                    };
                    for (i, fv) in fields.iter().enumerate() {
                        let fty = if i == 0 { payload_ty } else { None };
                        lifted_fields.push(self.from_mir_val_typed(fv, fty, &empty)?);
                    }
                } else {
                    let edecl = self
                        .enums
                        .get(en_name)
                        .or_else(|| self.enums.get(enum_name));
                    let en_subst: BTreeMap<String, TypeExpr> = edecl
                        .map(|ed| {
                            ed.type_params
                                .iter()
                                .cloned()
                                .zip(en_args.iter().cloned())
                                .collect()
                        })
                        .unwrap_or_default();
                    let vdecl = edecl.and_then(|ed| ed.variants.iter().find(|v| &v.name == variant));
                    for (i, fv) in fields.iter().enumerate() {
                        let fty = vdecl.and_then(|vd| vd.fields.get(i)).map(|f| &f.ty);
                        lifted_fields.push(self.from_mir_val_typed(fv, fty, &en_subst)?);
                    }
                }
                GhostVal::Enum {
                    enum_name: enum_name.clone(),
                    variant: variant.clone(),
                    fields: lifted_fields,
                }
            }
            MirValue::Map(m) => {
                let (k_ty, v_ty) = match &resolved {
                    Some(TypeExpr::Named { name, args, .. })
                        if (name == "Map" || name == "GhostMap") && args.len() == 2 =>
                    {
                        (Some(&args[0]), Some(&args[1]))
                    }
                    _ => (None, None),
                };
                let mut out = BTreeMap::new();
                for (k, val) in m {
                    out.insert(
                        self.from_mir_val_typed(k, k_ty, &empty)?,
                        self.from_mir_val_typed(val, v_ty, &empty)?,
                    );
                }
                GhostVal::Map(out)
            }
            MirValue::Set(s) => {
                let elem_ty = match &resolved {
                    Some(TypeExpr::Named { name, args, .. })
                        if (name == "Set" || name == "GhostSet") && args.len() == 1 =>
                    {
                        Some(&args[0])
                    }
                    _ => None,
                };
                let mut out = BTreeSet::new();
                for x in s {
                    out.insert(self.from_mir_val_typed(x, elem_ty, &empty)?);
                }
                GhostVal::Set(out)
            }
        })
    }

    fn bump_step(steps: &mut usize) -> Result<(), String> {
        *steps = steps.saturating_add(1);
        if *steps > MAX_TOTAL_STEPS {
            return Err(format!(
                "ghost predicate exceeded {} total evaluation steps",
                MAX_TOTAL_STEPS
            ));
        }
        Ok(())
    }

    fn eval_const(&self, expr: &Expr, depth: usize, steps: &mut usize) -> Result<GhostVal, String> {
        let mut cenv = EnvStack::new();
        match self.eval_expr(expr, &mut cenv, depth, steps)? {
            ControlFlow::Val(v) => Ok(v),
            _ => Err("unexpected control flow in const expression inside ghost predicate".into()),
        }
    }

    fn eval_fn_call(
        &self,
        fn_name: &str,
        args: &[GhostVal],
        depth: usize,
        steps: &mut usize,
    ) -> Result<GhostVal, String> {
        Self::bump_step(steps)?;
        if depth >= MAX_CALL_DEPTH {
            return Err(format!(
                "ghost predicate call depth exceeded {} while calling `{}`",
                MAX_CALL_DEPTH, fn_name
            ));
        }
        let f = self
            .fns
            .get(fn_name)
            .ok_or_else(|| format!("unknown function `{}` in ghost predicate", fn_name))?;
        if f.params.len() != args.len() {
            return Err(format!(
                "function `{}` expects {} arg(s), got {}",
                fn_name,
                f.params.len(),
                args.len()
            ));
        }
        let mut env = EnvStack::new();
        for (p, a) in f.params.iter().zip(args.iter()) {
            env.define(p.name.clone(), a.clone());
        }
        match self.eval_block(&f.body, &mut env, depth + 1, steps)? {
            ControlFlow::Val(v) | ControlFlow::Return(v) => Ok(v),
            ControlFlow::Break | ControlFlow::Continue => {
                Err(format!("unexpected loop control flow escaping `{}`", fn_name))
            }
        }
    }

    fn eval_block(
        &self,
        block: &Block,
        env: &mut EnvStack,
        depth: usize,
        steps: &mut usize,
    ) -> Result<ControlFlow, String> {
        for stmt in &block.stmts {
            match self.eval_stmt(stmt, env, depth, steps)? {
                ControlFlow::Val(_) => {}
                cf @ (ControlFlow::Return(_) | ControlFlow::Break | ControlFlow::Continue) => {
                    return Ok(cf);
                }
            }
        }
        if let Some(tail) = &block.tail {
            self.eval_expr(tail, env, depth, steps)
        } else {
            Ok(ControlFlow::Val(GhostVal::Unit))
        }
    }

    fn eval_stmt(
        &self,
        stmt: &Stmt,
        env: &mut EnvStack,
        depth: usize,
        steps: &mut usize,
    ) -> Result<ControlFlow, String> {
        match stmt {
            Stmt::Let { name, value, .. } => {
                let v = eval_val!(self.eval_expr(value, env, depth, steps));
                if name != "_" {
                    env.define(name.clone(), v);
                }
                Ok(ControlFlow::Val(GhostVal::Unit))
            }
            Stmt::LetTuple { names, value, .. } => {
                let v = eval_val!(self.eval_expr(value, env, depth, steps));
                let GhostVal::Tuple(xs) = v else {
                    return Err("tuple destructuring on non-tuple in ghost predicate".into());
                };
                if xs.len() != names.len() {
                    return Err("tuple destructuring arity mismatch in ghost predicate".into());
                }
                for (n, elem) in names.iter().zip(xs) {
                    if n != "_" {
                        env.define(n.clone(), elem);
                    }
                }
                Ok(ControlFlow::Val(GhostVal::Unit))
            }
            Stmt::LetRecord { fields, value, .. } => {
                let v = eval_val!(self.eval_expr(value, env, depth, steps));
                let GhostVal::Record {
                    fields: rfields, ..
                } = v
                else {
                    return Err("record destructuring on non-record in ghost predicate".into());
                };
                for (fname, bname, _) in fields {
                    let fv = rfields.get(fname).cloned().ok_or_else(|| {
                        format!("missing field `{}` in ghost record destructuring", fname)
                    })?;
                    if bname != "_" {
                        env.define(bname.clone(), fv);
                    }
                }
                Ok(ControlFlow::Val(GhostVal::Unit))
            }
            Stmt::Assign {
                target, op, value, ..
            } => {
                let rhs = eval_val!(self.eval_expr(value, env, depth, steps));
                let apply_op = |cur: GhostVal, rhs: GhostVal| -> Result<GhostVal, String> {
                    match op {
                        AssignOp::Set => Ok(rhs),
                        AssignOp::AddSet => self.eval_binop(BinOp::Add, cur, rhs),
                        AssignOp::SubSet => self.eval_binop(BinOp::Sub, cur, rhs),
                        AssignOp::MulSet => self.eval_binop(BinOp::Mul, cur, rhs),
                        AssignOp::DivSet => self.eval_binop(BinOp::Div, cur, rhs),
                        AssignOp::BitAndSet => self.eval_binop(BinOp::BitAnd, cur, rhs),
                        AssignOp::BitOrSet => self.eval_binop(BinOp::BitOr, cur, rhs),
                        AssignOp::BitXorSet => self.eval_binop(BinOp::BitXor, cur, rhs),
                        AssignOp::ShlSet => self.eval_binop(BinOp::Shl, cur, rhs),
                        AssignOp::ShrSet => self.eval_binop(BinOp::Shr, cur, rhs),
                    }
                };
                match &target.kind {
                    ExprKind::Ident(name) => {
                        let new_val = if *op == AssignOp::Set {
                            rhs
                        } else {
                            let cur = env.get(name).cloned().ok_or_else(|| {
                                format!("unbound variable `{}` in ghost assignment", name)
                            })?;
                            apply_op(cur, rhs)?
                        };
                        if !env.assign(name, new_val) {
                            return Err(format!(
                                "unbound variable `{}` in ghost assignment",
                                name
                            ));
                        }
                        Ok(ControlFlow::Val(GhostVal::Unit))
                    }
                    ExprKind::Field {
                        target: obj,
                        field,
                    } => {
                        if let ExprKind::Ident(root) = &obj.kind {
                            let cur_opt = env.get(root).and_then(|v| match v {
                                GhostVal::Record { fields, .. } => fields.get(field).cloned(),
                                _ => None,
                            });
                            let new_val = if *op == AssignOp::Set {
                                rhs
                            } else {
                                let cur = cur_opt.ok_or_else(|| {
                                    format!("unknown field `{}` in ghost assignment", field)
                                })?;
                                apply_op(cur, rhs)?
                            };
                            if let Some(GhostVal::Record { fields, .. }) = env.get_mut(root) {
                                fields.insert(field.clone(), new_val);
                                return Ok(ControlFlow::Val(GhostVal::Unit));
                            }
                        }
                        Err(format!(
                            "unsupported field assignment `{}` in ghost predicate",
                            field
                        ))
                    }
                    ExprKind::Index {
                        target: obj,
                        index,
                    } => {
                        let idx_v = eval_val!(self.eval_expr(index, env, depth, steps));
                        if let ExprKind::Ident(root) = &obj.kind {
                            match env.get_mut(root) {
                                Some(GhostVal::List(xs)) => {
                                    let i = idx_v.as_int()?;
                                    let u = checked_index(i, xs.len(), "list")?;
                                    let cur = xs[u].clone();
                                    xs[u] = apply_op(cur, rhs)?;
                                    return Ok(ControlFlow::Val(GhostVal::Unit));
                                }
                                Some(GhostVal::Map(m)) => {
                                    let new_val = if *op == AssignOp::Set {
                                        rhs
                                    } else {
                                        let cur = m.get(&idx_v).cloned().ok_or_else(|| {
                                            "missing map key in compound ghost assignment"
                                                .to_string()
                                        })?;
                                        apply_op(cur, rhs)?
                                    };
                                    m.insert(idx_v, new_val);
                                    return Ok(ControlFlow::Val(GhostVal::Unit));
                                }
                                _ => {}
                            }
                        }
                        Err("unsupported index assignment in ghost predicate".into())
                    }
                    _ => Err("unsupported assignment target in ghost predicate".into()),
                }
            }
            Stmt::Return { value, .. } => {
                let v = match value {
                    Some(e) => eval_val!(self.eval_expr(e, env, depth, steps)),
                    None => GhostVal::Unit,
                };
                Ok(ControlFlow::Return(v))
            }
            Stmt::Break { .. } => Ok(ControlFlow::Break),
            Stmt::Continue { .. } => Ok(ControlFlow::Continue),
            Stmt::Expr { expr: e, .. } => self.eval_expr(e, env, depth, steps),
            Stmt::While { cond, body, .. } => {
                let mut loop_steps = 0usize;
                loop {
                    loop_steps += 1;
                    Self::bump_step(steps)?;
                    if loop_steps > MAX_LOOP_ITERS {
                        return Err(format!(
                            "ghost predicate `while` loop exceeded {} iterations",
                            MAX_LOOP_ITERS
                        ));
                    }
                    if !eval_val!(self.eval_expr(cond, env, depth, steps)).as_bool()? {
                        break;
                    }
                    env.push_scope();
                    let body_cf = self.eval_block(body, env, depth, steps);
                    env.pop_scope();
                    match body_cf? {
                        ControlFlow::Val(_) | ControlFlow::Continue => {}
                        ControlFlow::Break => break,
                        ret @ ControlFlow::Return(_) => return Ok(ret),
                    }
                }
                Ok(ControlFlow::Val(GhostVal::Unit))
            }
            Stmt::For {
                binding,
                iter,
                body,
                ..
            } => {
                let items: Vec<GhostVal> = match &iter.kind {
                    ExprKind::Range { start, end } => {
                        let lo = eval_val!(self.eval_expr(start, env, depth, steps)).as_int()?;
                        let hi = eval_val!(self.eval_expr(end, env, depth, steps)).as_int()?;
                        if hi > lo && (hi - lo) as u128 > MAX_LOOP_ITERS as u128 {
                            return Err(format!(
                                "ghost predicate `for` range {}..{} exceeds {} iterations",
                                lo, hi, MAX_LOOP_ITERS
                            ));
                        }
                        (lo..hi).map(GhostVal::Int).collect()
                    }
                    _ => match eval_val!(self.eval_expr(iter, env, depth, steps)) {
                        GhostVal::List(xs) => xs,
                        GhostVal::Set(s) => s.into_iter().collect(),
                        other => {
                            return Err(format!(
                                "unsupported `for` iterable `{:?}` in ghost predicate",
                                other
                            ));
                        }
                    },
                };
                if items.len() > MAX_LOOP_ITERS {
                    return Err(format!(
                        "ghost predicate `for` iterable of length {} exceeds {} iterations",
                        items.len(),
                        MAX_LOOP_ITERS
                    ));
                }
                let mut loop_steps = 0usize;
                for item in items {
                    loop_steps += 1;
                    Self::bump_step(steps)?;
                    if loop_steps > MAX_LOOP_ITERS {
                        return Err(format!(
                            "ghost predicate `for` loop exceeded {} iterations",
                            MAX_LOOP_ITERS
                        ));
                    }
                    env.push_scope();
                    match binding {
                        ForBinding::Ident(var) => {
                            if var != "_" {
                                env.define(var.clone(), item);
                            }
                        }
                        ForBinding::Tuple(names) => {
                            let GhostVal::Tuple(xs) = item else {
                                env.pop_scope();
                                return Err(
                                    "tuple `for` binding on non-tuple element in ghost predicate"
                                        .into(),
                                );
                            };
                            if xs.len() != names.len() {
                                env.pop_scope();
                                return Err(
                                    "tuple `for` binding arity mismatch in ghost predicate".into(),
                                );
                            }
                            for (n, v) in names.iter().zip(xs) {
                                if n != "_" {
                                    env.define(n.clone(), v);
                                }
                            }
                        }
                    }
                    let body_cf = self.eval_block(body, env, depth, steps);
                    env.pop_scope();
                    match body_cf? {
                        ControlFlow::Val(_) | ControlFlow::Continue => {}
                        ControlFlow::Break => break,
                        ret @ ControlFlow::Return(_) => return Ok(ret),
                    }
                }
                Ok(ControlFlow::Val(GhostVal::Unit))
            }
            Stmt::Assert { cond, .. } => {
                let ok = eval_val!(self.eval_expr(cond, env, depth, steps)).as_bool()?;
                if !ok {
                    return Err("assert failed inside ghost predicate".into());
                }
                Ok(ControlFlow::Val(GhostVal::Unit))
            }
            Stmt::Ghost { body, .. } | Stmt::Phase { body, .. } => {
                env.push_scope();
                let res = self.eval_block(body, env, depth, steps);
                env.pop_scope();
                res
            }
            Stmt::Defer { .. } => Ok(ControlFlow::Val(GhostVal::Unit)),
        }
    }

    fn eval_expr(
        &self,
        expr: &Expr,
        env: &mut EnvStack,
        depth: usize,
        steps: &mut usize,
    ) -> Result<ControlFlow, String> {
        match &expr.kind {
            ExprKind::Int(n) => Ok(ControlFlow::Val(GhostVal::Int(*n as i128))),
            ExprKind::Float(x) => Ok(ControlFlow::Val(GhostVal::Float(*x))),
            ExprKind::Bool(b) => Ok(ControlFlow::Val(GhostVal::Bool(*b))),
            ExprKind::Str(s) => Ok(ControlFlow::Val(GhostVal::Text(s.clone()))),
            ExprKind::ByteStr(b) | ExprKind::CStr(b) => {
                Ok(ControlFlow::Val(GhostVal::Bytes(b.clone())))
            }
            ExprKind::UnitValue { value, unit } => {
                Ok(ControlFlow::Val(GhostVal::Int(
                    unit_value_scaled(*value, unit) as i128,
                )))
            }
            ExprKind::Ident(name) => {
                if let Some(v) = env.get(name) {
                    return Ok(ControlFlow::Val(v.clone()));
                }
                if name == "None" {
                    return Ok(ControlFlow::Val(GhostVal::Enum {
                        enum_name: "Option".into(),
                        variant: "None".into(),
                        fields: Vec::new(),
                    }));
                }
                if let Some(cexpr) = self.consts.get(name) {
                    return Ok(ControlFlow::Val(self.eval_const(cexpr, depth + 1, steps)?));
                }
                if let Some(cands) = self.variant_lookup.get(name) {
                    if cands.len() == 1 && cands[0].1 == 0 {
                        return Ok(ControlFlow::Val(GhostVal::Enum {
                            enum_name: cands[0].0.clone(),
                            variant: name.clone(),
                            fields: Vec::new(),
                        }));
                    }
                }
                Err(format!("unbound identifier `{}` in ghost predicate", name))
            }
            ExprKind::Unary { op, expr: inner } => {
                let v = eval_val!(self.eval_expr(inner, env, depth, steps));
                let res = match op {
                    UnOp::Neg => match v {
                        GhostVal::Int(n) => n
                            .checked_neg()
                            .map(GhostVal::Int)
                            .ok_or_else(|| "i128 negation overflow in ghost predicate".into()),
                        GhostVal::Float(x) => Ok(GhostVal::Float(-x)),
                        other => Err(format!("cannot negate `{:?}` in ghost predicate", other)),
                    },
                    UnOp::Not => Ok(GhostVal::Bool(!v.as_bool()?)),
                    UnOp::BitNot => Ok(GhostVal::Int(!v.as_int()?)),
                }?;
                Ok(ControlFlow::Val(res))
            }
            ExprKind::Binary { op, left, right } => {
                match op {
                    BinOp::And => {
                        let l = eval_val!(self.eval_expr(left, env, depth, steps)).as_bool()?;
                        if !l {
                            return Ok(ControlFlow::Val(GhostVal::Bool(false)));
                        }
                        let r = eval_val!(self.eval_expr(right, env, depth, steps)).as_bool()?;
                        return Ok(ControlFlow::Val(GhostVal::Bool(r)));
                    }
                    BinOp::Or => {
                        let l = eval_val!(self.eval_expr(left, env, depth, steps)).as_bool()?;
                        if l {
                            return Ok(ControlFlow::Val(GhostVal::Bool(true)));
                        }
                        let r = eval_val!(self.eval_expr(right, env, depth, steps)).as_bool()?;
                        return Ok(ControlFlow::Val(GhostVal::Bool(r)));
                    }
                    BinOp::Implies => {
                        let l = eval_val!(self.eval_expr(left, env, depth, steps)).as_bool()?;
                        if !l {
                            return Ok(ControlFlow::Val(GhostVal::Bool(true)));
                        }
                        let r = eval_val!(self.eval_expr(right, env, depth, steps)).as_bool()?;
                        return Ok(ControlFlow::Val(GhostVal::Bool(r)));
                    }
                    _ => {}
                }
                let lv = eval_val!(self.eval_expr(left, env, depth, steps));
                let rv = eval_val!(self.eval_expr(right, env, depth, steps));
                Ok(ControlFlow::Val(self.eval_binop(*op, lv, rv)?))
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(en_name) = &target.kind {
                    if let Some(dmap) = self.enum_discriminants.get(en_name) {
                        if dmap.contains_key(field) && !env.contains_key(en_name) {
                            return Ok(ControlFlow::Val(GhostVal::Enum {
                                enum_name: en_name.clone(),
                                variant: field.clone(),
                                fields: Vec::new(),
                            }));
                        }
                    }
                }
                let tv = eval_val!(self.eval_expr(target, env, depth, steps));
                let res = match tv {
                    GhostVal::Record { fields, name } => {
                        fields.get(field).cloned().ok_or_else(|| {
                            format!(
                                "unknown field `{}` on record `{}` in ghost predicate",
                                field, name
                            )
                        })?
                    }
                    GhostVal::Tuple(xs) => {
                        let idx = field.parse::<usize>().map_err(|_| {
                            format!("invalid tuple field `{}` in ghost predicate", field)
                        })?;
                        xs.get(idx).cloned().ok_or_else(|| {
                            format!("tuple index {} out of bounds in ghost predicate", idx)
                        })?
                    }
                    GhostVal::Bytes(b) if field == "len" => GhostVal::Int(b.len() as i128),
                    other => {
                        return Err(format!(
                            "cannot access field `{}` on `{:?}` in ghost predicate",
                            field, other
                        ));
                    }
                };
                Ok(ControlFlow::Val(res))
            }
            ExprKind::TupleIndex { target, index } => {
                let tv = eval_val!(self.eval_expr(target, env, depth, steps));
                match tv {
                    GhostVal::Tuple(xs) => xs
                        .get(*index)
                        .cloned()
                        .map(ControlFlow::Val)
                        .ok_or_else(|| {
                            format!("tuple index {} out of bounds in ghost predicate", index)
                        }),
                    other => Err(format!(
                        "tuple index .{} on non-tuple `{:?}` in ghost predicate",
                        index, other
                    )),
                }
            }
            ExprKind::Index { target, index } => {
                let tv = eval_val!(self.eval_expr(target, env, depth, steps));
                let iv = eval_val!(self.eval_expr(index, env, depth, steps));
                let res = match tv {
                    GhostVal::List(xs) => {
                        let i = iv.as_int()?;
                        let u = checked_index(i, xs.len(), "list")?;
                        xs[u].clone()
                    }
                    GhostVal::Bytes(b) => {
                        let i = iv.as_int()?;
                        let u = checked_index(i, b.len(), "bytes")?;
                        GhostVal::Int(b[u] as i128)
                    }
                    GhostVal::Map(m) => m
                        .get(&iv)
                        .cloned()
                        .ok_or_else(|| format!("map key `{:?}` not found in ghost predicate", iv))?,
                    other => {
                        return Err(format!(
                            "cannot index `{:?}` in ghost predicate",
                            other
                        ));
                    }
                };
                Ok(ControlFlow::Val(res))
            }
            ExprKind::Tuple(es) => {
                let mut out = Vec::with_capacity(es.len());
                for e in es {
                    out.push(eval_val!(self.eval_expr(e, env, depth, steps)));
                }
                Ok(ControlFlow::Val(GhostVal::Tuple(out)))
            }
            ExprKind::List(es) => {
                let mut out = Vec::with_capacity(es.len());
                for e in es {
                    out.push(eval_val!(self.eval_expr(e, env, depth, steps)));
                }
                Ok(ControlFlow::Val(GhostVal::List(out)))
            }
            ExprKind::ArrayRepeat { value, len } => {
                let v = eval_val!(self.eval_expr(value, env, depth, steps));
                Ok(ControlFlow::Val(GhostVal::List(vec![v; *len])))
            }
            ExprKind::RecordLit { name, fields, .. } => {
                let mut map = BTreeMap::new();
                for (k, e) in fields {
                    map.insert(k.clone(), eval_val!(self.eval_expr(e, env, depth, steps)));
                }
                Ok(ControlFlow::Val(GhostVal::Record {
                    name: name.clone(),
                    fields: map,
                }))
            }
            ExprKind::RecordUpdate {
                name, base, fields, ..
            } => {
                let GhostVal::Record {
                    fields: mut map,
                    name: bname,
                } = eval_val!(self.eval_expr(base, env, depth, steps))
                else {
                    return Err("record update base is not a record in ghost predicate".into());
                };
                for (k, e) in fields {
                    map.insert(k.clone(), eval_val!(self.eval_expr(e, env, depth, steps)));
                }
                Ok(ControlFlow::Val(GhostVal::Record {
                    name: if name.is_empty() { bname } else { name.clone() },
                    fields: map,
                }))
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                if eval_val!(self.eval_expr(cond, env, depth, steps)).as_bool()? {
                    env.push_scope();
                    let res = self.eval_block(then_block, env, depth, steps);
                    env.pop_scope();
                    res
                } else if let Some(eb) = else_branch {
                    env.push_scope();
                    let res = self.eval_expr(eb, env, depth, steps);
                    env.pop_scope();
                    res
                } else {
                    Ok(ControlFlow::Val(GhostVal::Unit))
                }
            }
            ExprKind::Block(b) | ExprKind::Unsafe(b) | ExprKind::Wrapping(b) => {
                env.push_scope();
                let res = self.eval_block(b, env, depth, steps);
                env.pop_scope();
                res
            }
            ExprKind::Match { scrutinee, arms } => {
                let sv = eval_val!(self.eval_expr(scrutinee, env, depth, steps));
                for arm in arms {
                    for pat in &arm.patterns {
                        let mut bindings = BTreeMap::new();
                        if self.match_pattern(pat, &sv, &mut bindings, depth, steps)? {
                            env.push_scope();
                            for (k, v) in bindings {
                                env.define(k, v);
                            }
                            if let Some(g) = &arm.guard {
                                match self.eval_expr(g, env, depth, steps) {
                                    Ok(ControlFlow::Val(gv)) => match gv.as_bool() {
                                        Ok(true) => {}
                                        Ok(false) => {
                                            env.pop_scope();
                                            continue;
                                        }
                                        Err(e) => {
                                            env.pop_scope();
                                            return Err(e);
                                        }
                                    },
                                    Ok(cf) => {
                                        env.pop_scope();
                                        return Ok(cf);
                                    }
                                    Err(e) => {
                                        env.pop_scope();
                                        return Err(e);
                                    }
                                }
                            }
                            let res = self.eval_expr(&arm.body, env, depth, steps);
                            env.pop_scope();
                            return res;
                        }
                    }
                }
                Err("non-exhaustive match in ghost predicate".into())
            }
            ExprKind::MatchPred { scrutinee, patterns } => {
                let d = taut_syntax::desugar_match_pred(scrutinee, patterns, expr.span, expr.id);
                self.eval_expr(&d, env, depth, steps)
            }
            ExprKind::Cast { expr: inner, ty, .. } => {
                let v = eval_val!(self.eval_expr(inner, env, depth, steps));
                let res = match ty.display_name().as_str() {
                    "Int" | "Int64" | "Int32" | "Int16" | "Int8" | "UInt64" | "UInt32"
                    | "UInt16" | "UInt8" | "Byte" => match v {
                        GhostVal::Int(n) => Ok(GhostVal::Int(n)),
                        GhostVal::Bool(b) => Ok(GhostVal::Int(if b { 1 } else { 0 })),
                        GhostVal::Float(x) => Ok(GhostVal::Int(x as i128)),
                        other => Err(format!("cannot cast `{:?}` to integer in ghost predicate", other)),
                    },
                    "Float" | "Float64" | "Float32" => match v {
                        GhostVal::Int(n) => Ok(GhostVal::Float(n as f64)),
                        GhostVal::Float(x) => Ok(GhostVal::Float(x)),
                        other => Err(format!("cannot cast `{:?}` to float in ghost predicate", other)),
                    },
                    "Bool" => match v {
                        GhostVal::Bool(b) => Ok(GhostVal::Bool(b)),
                        GhostVal::Int(n) => Ok(GhostVal::Bool(n != 0)),
                        other => Err(format!("cannot cast `{:?}` to Bool in ghost predicate", other)),
                    },
                    _ => Ok(v),
                }?;
                Ok(ControlFlow::Val(res))
            }
            ExprKind::Quantifier {
                is_forall,
                var,
                var_ty,
                lo,
                hi,
                body,
                ..
            } => {
                if var_ty.is_some() {
                    return Err(
                        "unbounded quantifier inside `@verify.model_check` ghost predicate cannot be executed finitely (use bounded `forall i in lo..hi => ...`)"
                            .into(),
                    );
                }
                let lo_i = eval_val!(self.eval_expr(lo, env, depth, steps)).as_int()?;
                let hi_i = eval_val!(self.eval_expr(hi, env, depth, steps)).as_int()?;
                if hi_i > lo_i && (hi_i - lo_i) as u128 > MAX_LOOP_ITERS as u128 {
                    return Err(format!(
                        "quantifier range {}..{} exceeds {} iterations in ghost predicate",
                        lo_i, hi_i, MAX_LOOP_ITERS
                    ));
                }
                for i in lo_i..hi_i {
                    Self::bump_step(steps)?;
                    env.push_scope();
                    env.define(var.clone(), GhostVal::Int(i));
                    let body_cf = self.eval_expr(body, env, depth, steps);
                    env.pop_scope();
                    let ok = eval_val!(body_cf).as_bool()?;
                    if *is_forall && !ok {
                        return Ok(ControlFlow::Val(GhostVal::Bool(false)));
                    }
                    if !*is_forall && ok {
                        return Ok(ControlFlow::Val(GhostVal::Bool(true)));
                    }
                }
                Ok(ControlFlow::Val(GhostVal::Bool(*is_forall)))
            }
            ExprKind::Call { callee, args } => self.eval_call(callee, args, env, depth, steps),
            ExprKind::GenericInst { expr: inner, .. } => self.eval_expr(inner, env, depth, steps),
            ExprKind::Try(inner) => match eval_val!(self.eval_expr(inner, env, depth, steps)) {
                GhostVal::Enum {
                    variant,
                    mut fields,
                    ..
                } if (variant == "Some" || variant == "Ok") && fields.len() == 1 => {
                    Ok(ControlFlow::Val(fields.remove(0)))
                }
                other => Err(format!(
                    "`?` encountered `{:?}` in ghost predicate",
                    other
                )),
            },
            other => Err(format!(
                "unsupported expression `{:?}` in `@verify.model_check` ghost predicate",
                other
            )),
        }
    }

    fn eval_binop(&self, op: BinOp, lv: GhostVal, rv: GhostVal) -> Result<GhostVal, String> {
        match op {
            BinOp::Eq => Ok(GhostVal::Bool(ghost_val_eq(&lv, &rv))),
            BinOp::Ne => Ok(GhostVal::Bool(!ghost_val_eq(&lv, &rv))),
            BinOp::Lt => match (&lv, &rv) {
                (GhostVal::Float(a), GhostVal::Float(b)) => Ok(GhostVal::Bool(a < b)),
                _ => Ok(GhostVal::Bool(lv < rv)),
            },
            BinOp::Le => match (&lv, &rv) {
                (GhostVal::Float(a), GhostVal::Float(b)) => Ok(GhostVal::Bool(a <= b)),
                _ => Ok(GhostVal::Bool(lv <= rv)),
            },
            BinOp::Gt => match (&lv, &rv) {
                (GhostVal::Float(a), GhostVal::Float(b)) => Ok(GhostVal::Bool(a > b)),
                _ => Ok(GhostVal::Bool(lv > rv)),
            },
            BinOp::Ge => match (&lv, &rv) {
                (GhostVal::Float(a), GhostVal::Float(b)) => Ok(GhostVal::Bool(a >= b)),
                _ => Ok(GhostVal::Bool(lv >= rv)),
            },
            BinOp::Concat => match (lv, rv) {
                (GhostVal::Text(mut a), GhostVal::Text(b)) => {
                    a.push_str(&b);
                    Ok(GhostVal::Text(a))
                }
                (GhostVal::List(mut a), GhostVal::List(b)) => {
                    a.extend(b);
                    Ok(GhostVal::List(a))
                }
                _ => Err("invalid `++` operands in ghost predicate".into()),
            },
            BinOp::Add => match (lv, rv) {
                (GhostVal::Int(a), GhostVal::Int(b)) => a
                    .checked_add(b)
                    .map(GhostVal::Int)
                    .ok_or_else(|| "i128 addition overflow in ghost predicate".into()),
                (GhostVal::Float(a), GhostVal::Float(b)) => Ok(GhostVal::Float(a + b)),
                _ => Err("invalid `+` operands in ghost predicate".into()),
            },
            BinOp::Sub => match (lv, rv) {
                (GhostVal::Int(a), GhostVal::Int(b)) => a
                    .checked_sub(b)
                    .map(GhostVal::Int)
                    .ok_or_else(|| "i128 subtraction overflow in ghost predicate".into()),
                (GhostVal::Float(a), GhostVal::Float(b)) => Ok(GhostVal::Float(a - b)),
                _ => Err("invalid `-` operands in ghost predicate".into()),
            },
            BinOp::Mul => match (lv, rv) {
                (GhostVal::Int(a), GhostVal::Int(b)) => a
                    .checked_mul(b)
                    .map(GhostVal::Int)
                    .ok_or_else(|| "i128 multiplication overflow in ghost predicate".into()),
                (GhostVal::Float(a), GhostVal::Float(b)) => Ok(GhostVal::Float(a * b)),
                _ => Err("invalid `*` operands in ghost predicate".into()),
            },
            BinOp::Div => match (lv, rv) {
                (GhostVal::Int(a), GhostVal::Int(b)) => {
                    if b == 0 {
                        return Err("division by zero in ghost predicate".into());
                    }
                    a.checked_div(b)
                        .map(GhostVal::Int)
                        .ok_or_else(|| "i128 division overflow in ghost predicate".into())
                }
                (GhostVal::Float(a), GhostVal::Float(b)) => Ok(GhostVal::Float(a / b)),
                _ => Err("invalid `/` operands in ghost predicate".into()),
            },
            BinOp::Mod => match (lv, rv) {
                (GhostVal::Int(a), GhostVal::Int(b)) => {
                    if b == 0 {
                        return Err("modulo by zero in ghost predicate".into());
                    }
                    a.checked_rem(b)
                        .map(GhostVal::Int)
                        .ok_or_else(|| "i128 modulo overflow in ghost predicate".into())
                }
                _ => Err("invalid `%` operands in ghost predicate".into()),
            },
            BinOp::BitAnd => Ok(GhostVal::Int(lv.as_int()? & rv.as_int()?)),
            BinOp::BitOr => Ok(GhostVal::Int(lv.as_int()? | rv.as_int()?)),
            BinOp::BitXor => Ok(GhostVal::Int(lv.as_int()? ^ rv.as_int()?)),
            BinOp::Shl => {
                let lhs = lv.as_int()?;
                let s = rv.as_int()?;
                if !(0..128).contains(&s) {
                    return Err(format!("invalid shift count {} in ghost predicate", s));
                }
                let sh = s as u32;
                let shifted = lhs.wrapping_shl(sh);
                if (shifted >> sh) != lhs {
                    return Err(format!(
                        "i128 left-shift overflow ({} << {}) in ghost predicate",
                        lhs, sh
                    ));
                }
                Ok(GhostVal::Int(shifted))
            }
            BinOp::Shr => {
                let s = rv.as_int()?;
                if !(0..128).contains(&s) {
                    return Err(format!("invalid shift count {} in ghost predicate", s));
                }
                Ok(GhostVal::Int(lv.as_int()? >> (s as u32)))
            }
            _ => Err(format!("unsupported binary op `{:?}` in ghost predicate", op)),
        }
    }

    fn eval_call(
        &self,
        callee: &Expr,
        args: &[CallArg],
        env: &mut EnvStack,
        depth: usize,
        steps: &mut usize,
    ) -> Result<ControlFlow, String> {
        let mut evaled: Vec<GhostVal> = Vec::with_capacity(args.len());
        for a in args {
            evaled.push(eval_val!(self.eval_expr(&a.value, env, depth, steps)));
        }

        // Unwrap GenericInst callee
        let callee_inner = match &callee.kind {
            ExprKind::GenericInst { expr, .. } => expr.as_ref(),
            _ => callee,
        };

        match &callee_inner.kind {
            ExprKind::Ident(name) => {
                match name.as_str() {
                    "len" if evaled.len() == 1 => {
                        return Ok(ControlFlow::Val(self.eval_len(&evaled[0])?));
                    }
                    "abs" if evaled.len() == 1 => {
                        let n = evaled[0].as_int()?;
                        return n
                            .checked_abs()
                            .map(|v| ControlFlow::Val(GhostVal::Int(v)))
                            .ok_or_else(|| "abs overflow in ghost predicate".into());
                    }
                    "min" if evaled.len() == 2 => {
                        let pick_first = match (&evaled[0], &evaled[1]) {
                            (GhostVal::Float(a), GhostVal::Float(b)) => a <= b,
                            _ => evaled[0] <= evaled[1],
                        };
                        return Ok(ControlFlow::Val(if pick_first {
                            evaled[0].clone()
                        } else {
                            evaled[1].clone()
                        }));
                    }
                    "max" if evaled.len() == 2 => {
                        let pick_first = match (&evaled[0], &evaled[1]) {
                            (GhostVal::Float(a), GhostVal::Float(b)) => a >= b,
                            _ => evaled[0] >= evaled[1],
                        };
                        return Ok(ControlFlow::Val(if pick_first {
                            evaled[0].clone()
                        } else {
                            evaled[1].clone()
                        }));
                    }
                    "Some" if evaled.len() == 1 => {
                        return Ok(ControlFlow::Val(GhostVal::Enum {
                            enum_name: "Option".into(),
                            variant: "Some".into(),
                            fields: evaled,
                        }));
                    }
                    "Ok" if evaled.len() == 1 => {
                        return Ok(ControlFlow::Val(GhostVal::Enum {
                            enum_name: "Result".into(),
                            variant: "Ok".into(),
                            fields: evaled,
                        }));
                    }
                    "Err" if evaled.len() == 1 => {
                        return Ok(ControlFlow::Val(GhostVal::Enum {
                            enum_name: "Result".into(),
                            variant: "Err".into(),
                            fields: evaled,
                        }));
                    }
                    _ => {}
                }
                if self.fns.contains_key(name) {
                    return Ok(ControlFlow::Val(
                        self.eval_fn_call(name, &evaled, depth + 1, steps)?,
                    ));
                }
                if let Some(cands) = self.variant_lookup.get(name) {
                    if let Some((en_name, _)) = cands.iter().find(|(_, ar)| *ar == evaled.len()) {
                        return Ok(ControlFlow::Val(GhostVal::Enum {
                            enum_name: en_name.clone(),
                            variant: name.clone(),
                            fields: evaled,
                        }));
                    }
                }
                Err(format!("unknown callee `{}` in ghost predicate", name))
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::Ident(type_or_var) = &target.kind {
                    if !env.contains_key(type_or_var) {
                        if self.distinct_types.contains(type_or_var)
                            && (field == "from" || field == "new")
                            && evaled.len() == 1
                        {
                            return Ok(ControlFlow::Val(evaled.remove(0)));
                        }
                        if let Some(dmap) = self.enum_discriminants.get(type_or_var) {
                            if dmap.contains_key(field) {
                                return Ok(ControlFlow::Val(GhostVal::Enum {
                                    enum_name: type_or_var.clone(),
                                    variant: field.clone(),
                                    fields: evaled,
                                }));
                            }
                        }
                        let qname = format!("{}.{}", type_or_var, field);
                        if self.fns.contains_key(&qname) {
                            return Ok(ControlFlow::Val(
                                self.eval_fn_call(&qname, &evaled, depth + 1, steps)?,
                            ));
                        }
                        if (type_or_var == "Option" && field == "Some" && evaled.len() == 1)
                            || (type_or_var == "Result"
                                && (field == "Ok" || field == "Err")
                                && evaled.len() == 1)
                        {
                            return Ok(ControlFlow::Val(GhostVal::Enum {
                                enum_name: type_or_var.clone(),
                                variant: field.clone(),
                                fields: evaled,
                            }));
                        }
                    }
                }

                let recv = eval_val!(self.eval_expr(target, env, depth, steps));
                match field.as_str() {
                    "raw" if evaled.is_empty() => return Ok(ControlFlow::Val(recv)),
                    "tag" if evaled.is_empty() => {
                        if let GhostVal::Enum {
                            enum_name, variant, ..
                        } = &recv
                        {
                            if let Some(d) = self
                                .enum_discriminants
                                .get(enum_name)
                                .and_then(|m| m.get(variant))
                            {
                                return Ok(ControlFlow::Val(GhostVal::Int(*d)));
                            }
                            for m in self.enum_discriminants.values() {
                                if let Some(d) = m.get(variant) {
                                    return Ok(ControlFlow::Val(GhostVal::Int(*d)));
                                }
                            }
                        }
                        return Err(format!(
                            "cannot evaluate `.tag()` on `{:?}` in ghost predicate",
                            recv
                        ));
                    }
                    "len" if evaled.is_empty() => {
                        return Ok(ControlFlow::Val(self.eval_len(&recv)?));
                    }
                    "is_empty" if evaled.is_empty() => {
                        let GhostVal::Int(n) = self.eval_len(&recv)? else {
                            unreachable!()
                        };
                        return Ok(ControlFlow::Val(GhostVal::Bool(n == 0)));
                    }
                    "contains" if evaled.len() == 1 => match &recv {
                        GhostVal::List(xs) => {
                            return Ok(ControlFlow::Val(GhostVal::Bool(
                                xs.iter().any(|x| ghost_val_eq(x, &evaled[0])),
                            )));
                        }
                        GhostVal::Set(s) => {
                            return Ok(ControlFlow::Val(GhostVal::Bool(s.contains(&evaled[0]))));
                        }
                        GhostVal::Map(m) => {
                            return Ok(ControlFlow::Val(GhostVal::Bool(
                                m.contains_key(&evaled[0]),
                            )));
                        }
                        _ => {}
                    },
                    "contains_key" if evaled.len() == 1 => {
                        if let GhostVal::Map(m) = &recv {
                            return Ok(ControlFlow::Val(GhostVal::Bool(
                                m.contains_key(&evaled[0]),
                            )));
                        }
                    }
                    "get" if evaled.len() == 1 => match &recv {
                        GhostVal::Map(m) => {
                            return Ok(ControlFlow::Val(match m.get(&evaled[0]) {
                                Some(v) => GhostVal::Enum {
                                    enum_name: "Option".into(),
                                    variant: "Some".into(),
                                    fields: vec![v.clone()],
                                },
                                None => GhostVal::Enum {
                                    enum_name: "Option".into(),
                                    variant: "None".into(),
                                    fields: Vec::new(),
                                },
                            }));
                        }
                        GhostVal::List(xs) => {
                            let i = evaled[0].as_int()?;
                            let found = usize::try_from(i).ok().and_then(|u| xs.get(u)).cloned();
                            return Ok(ControlFlow::Val(match found {
                                Some(v) => GhostVal::Enum {
                                    enum_name: "Option".into(),
                                    variant: "Some".into(),
                                    fields: vec![v],
                                },
                                None => GhostVal::Enum {
                                    enum_name: "Option".into(),
                                    variant: "None".into(),
                                    fields: Vec::new(),
                                },
                            }));
                        }
                        _ => {}
                    },
                    "is_some" if evaled.is_empty() => {
                        if let GhostVal::Enum { variant, .. } = &recv {
                            return Ok(ControlFlow::Val(GhostVal::Bool(variant == "Some")));
                        }
                    }
                    "is_none" if evaled.is_empty() => {
                        if let GhostVal::Enum { variant, .. } = &recv {
                            return Ok(ControlFlow::Val(GhostVal::Bool(variant == "None")));
                        }
                    }
                    "is_ok" if evaled.is_empty() => {
                        if let GhostVal::Enum { variant, .. } = &recv {
                            return Ok(ControlFlow::Val(GhostVal::Bool(variant == "Ok")));
                        }
                    }
                    "is_err" if evaled.is_empty() => {
                        if let GhostVal::Enum { variant, .. } = &recv {
                            return Ok(ControlFlow::Val(GhostVal::Bool(variant == "Err")));
                        }
                    }
                    "unwrap" if evaled.is_empty() => {
                        if let GhostVal::Enum {
                            variant,
                            mut fields,
                            ..
                        } = recv
                        {
                            if (variant == "Some" || variant == "Ok") && fields.len() == 1 {
                                return Ok(ControlFlow::Val(fields.remove(0)));
                            }
                            return Err(format!("unwrap called on `{}` in ghost predicate", variant));
                        }
                    }
                    _ => {}
                }

                let recv_ty = match &recv {
                    GhostVal::Record { name, .. } => Some(name.clone()),
                    GhostVal::Enum { enum_name, .. } if !enum_name.is_empty() => {
                        Some(enum_name.clone())
                    }
                    _ => None,
                };
                if let Some(tname) = recv_ty {
                    if let Some(qname) = self.methods.get(&(tname.clone(), field.clone())) {
                        let mut full_args = Vec::with_capacity(evaled.len() + 1);
                        full_args.push(recv);
                        full_args.extend(evaled);
                        return Ok(ControlFlow::Val(
                            self.eval_fn_call(qname, &full_args, depth + 1, steps)?,
                        ));
                    }
                }
                let matching: Vec<&String> = self
                    .methods
                    .iter()
                    .filter(|((_, m), q)| {
                        m == field
                            && self
                                .fns
                                .get(*q)
                                .is_some_and(|f| f.params.len() == evaled.len() + 1)
                    })
                    .map(|(_, q)| q)
                    .collect();
                if matching.len() == 1 {
                    let mut full_args = Vec::with_capacity(evaled.len() + 1);
                    full_args.push(recv);
                    full_args.extend(evaled);
                    return Ok(ControlFlow::Val(self.eval_fn_call(
                        matching[0],
                        &full_args,
                        depth + 1,
                        steps,
                    )?));
                }

                Err(format!(
                    "unknown method `{}` on `{:?}` in ghost predicate",
                    field, recv
                ))
            }
            _ => Err("indirect call unsupported in ghost predicate".into()),
        }
    }

    fn eval_len(&self, v: &GhostVal) -> Result<GhostVal, String> {
        let n = match v {
            GhostVal::List(xs) => xs.len(),
            GhostVal::Set(s) => s.len(),
            GhostVal::Map(m) => m.len(),
            GhostVal::Text(s) => s.len(),
            GhostVal::Bytes(b) => b.len(),
            other => {
                return Err(format!(
                    "cannot take `.len()` of `{:?}` in ghost predicate",
                    other
                ));
            }
        };
        Ok(GhostVal::Int(n as i128))
    }

    fn match_pattern(
        &self,
        pat: &Pattern,
        val: &GhostVal,
        bindings: &mut BTreeMap<String, GhostVal>,
        depth: usize,
        steps: &mut usize,
    ) -> Result<bool, String> {
        match pat {
            Pattern::Wildcard(_) => Ok(true),
            Pattern::Int(n, _) => Ok(matches!(val, GhostVal::Int(v) if *v == *n as i128)),
            Pattern::Bool(b, _) => Ok(matches!(val, GhostVal::Bool(v) if *v == *b)),
            Pattern::Str(s, _) => Ok(matches!(val, GhostVal::Text(v) if v == s)),
            Pattern::Ident(name, _) => {
                if name == "None" {
                    return Ok(matches!(val, GhostVal::Enum { variant, .. } if variant == "None"));
                }
                if let Some(cexpr) = self.consts.get(name) {
                    let cv = self.eval_const(cexpr, depth + 1, steps)?;
                    return Ok(ghost_val_eq(val, &cv));
                }
                if self.variant_lookup.contains_key(name) {
                    if let GhostVal::Enum {
                        variant, fields, ..
                    } = val
                    {
                        if variant == name && fields.is_empty() {
                            return Ok(true);
                        }
                    }
                }
                if name != "_" {
                    bindings.insert(name.clone(), val.clone());
                }
                Ok(true)
            }
            Pattern::Variant { name, binding, .. } => {
                let short = name.rsplit('.').next().unwrap_or(name);
                if let GhostVal::Enum {
                    variant, fields, ..
                } = val
                {
                    if variant != short {
                        return Ok(false);
                    }
                    if let Some(b) = binding {
                        if fields.len() != 1 {
                            return Ok(false);
                        }
                        if b != "_" {
                            bindings.insert(b.clone(), fields[0].clone());
                        }
                        return Ok(true);
                    }
                    return Ok(fields.is_empty());
                }
                Ok(false)
            }
            Pattern::VariantMulti { name, patterns, .. } => {
                let short = name.rsplit('.').next().unwrap_or(name);
                if let GhostVal::Enum {
                    variant, fields, ..
                } = val
                {
                    if variant != short || fields.len() != patterns.len() {
                        return Ok(false);
                    }
                    for (p, fv) in patterns.iter().zip(fields.iter()) {
                        if !self.match_pattern(p, fv, bindings, depth, steps)? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                Ok(false)
            }
            Pattern::Tuple(pats, _) => {
                let GhostVal::Tuple(xs) = val else {
                    return Ok(false);
                };
                if xs.len() != pats.len() {
                    return Ok(false);
                }
                for (p, x) in pats.iter().zip(xs.iter()) {
                    if !self.match_pattern(p, x, bindings, depth, steps)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Pattern::Record { fields, .. } => {
                let GhostVal::Record {
                    fields: rfields, ..
                } = val
                else {
                    return Ok(false);
                };
                for (fname, fpat) in fields {
                    let Some(fv) = rfields.get(fname) else {
                        return Ok(false);
                    };
                    if !self.match_pattern(fpat, fv, bindings, depth, steps)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Pattern::Range {
                start,
                end,
                inclusive,
                ..
            } => {
                if let GhostVal::Int(n) = val {
                    let lo = *start as i128;
                    let hi = *end as i128;
                    Ok(if *inclusive {
                        *n >= lo && *n <= hi
                    } else {
                        *n >= lo && *n < hi
                    })
                } else {
                    Ok(false)
                }
            }
            Pattern::Bind { name, pat: inner, .. } => {
                if self.match_pattern(inner, val, bindings, depth, steps)? {
                    if name != "_" {
                        bindings.insert(name.clone(), val.clone());
                    }
                    Ok(true)
                } else {
                    Ok(false)
                }
            }
            Pattern::ConstRange { .. } => {
                Err("unexpanded ConstRange pattern in ghost predicate".into())
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn r2_f15_ghost_for_list_and_set_enforce_max_loop_iters() {
        let src = r#"
ghost pure fn sum_list(xs List[Int]) Bool {
    var total = 0
    for x in xs {
        total += x
    }
    total >= 0
}
"#;
        let prog = taut_syntax::parse(src).expect("parse");
        let env = GhostPredEnv::from_program(&prog);
        let empty_mir = taut_mir::MirProgram {
            functions: Vec::new(),
            rodata_arrays: BTreeMap::new(),
            static_globals: BTreeMap::new(),
        };
        let huge_list = MirValue::List(vec![MirValue::Int(1); MAX_LOOP_ITERS + 1]);
        let res = env.eval_pred(&empty_mir, "sum_list", &[huge_list]);
        assert!(
            res.is_err() && res.as_ref().unwrap_err().contains("exceeds"),
            "Finding #15: `for` over list > MAX_LOOP_ITERS must fail closed, got {:?}",
            res
        );
    }

    #[test]
    fn r3_3_ghost_alias_depth_cap_fails_closed() {
        let mut src = String::from("pub alias A0 = UInt64\n");
        for i in 1..=17 {
            src.push_str(&format!("pub alias A{} = A{}\n", i, i - 1));
        }
        src.push_str("ghost pure fn check_deep(x A17) Bool { x >= 0 }\n");
        let prog = taut_syntax::parse(&src).expect("parse deep alias");
        let env = GhostPredEnv::from_program(&prog);
        let empty_mir = taut_mir::MirProgram {
            functions: Vec::new(),
            rodata_arrays: BTreeMap::new(),
            static_globals: BTreeMap::new(),
        };
        let res = env.eval_pred(&empty_mir, "check_deep", &[MirValue::Int(-1)]);
        assert!(
            res.is_err() && res.as_ref().unwrap_err().contains("depth exceeded"),
            "R3 #3: >16-hop alias chain must fail closed instead of silently falling back to signed i64, got {:?}",
            res
        );
    }
}
