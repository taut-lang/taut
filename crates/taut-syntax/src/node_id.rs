//! Stable per-AST-node identity (`NodeId`), macro/comptime expansion provenance (`NodeProvenance`),
//! and sound proof attribution keys (`ProofKey`, `ProofSet`).
//!
//! Every expression (`Expr`) and assignment statement (`Stmt::Assign`) in a parsed/expanded
//! `Program` receives a deterministic, unique, non-zero `NodeId` within that compilation.
//! Synthetic nodes created after verification default to `NodeId::DUMMY` (`NodeId(0)`), which
//! NEVER matches any `ProofKey` (fail-closed by construction).

use crate::ast::*;
use crate::span::Span;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Unique per-compilation AST node identifier (`NodeId(0)` is `DUMMY` / unattributed).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Serialize, Deserialize)]
pub struct NodeId(pub u32);

impl NodeId {
    pub const DUMMY: Self = Self(0);

    #[inline]
    pub const fn is_valid(self) -> bool {
        self.0 != 0
    }
}

/// Structured origin tag for synthetic AST nodes produced by frontend expansion or desugaring (`D-03`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum DesugarOrigin {
    MacroExpansion,
    ComptimeEval,
    Derive,
    RecordUpdate,
    CompoundAssign,
    LetTuple,
    LetRecord,
    ForLoop,
    TryOp,
    Bitfield,
}

/// Source and macro/comptime/desugar provenance for a `NodeId`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NodeProvenance {
    /// Original source span where this node's syntax came from.
    pub origin_span: Span,
    /// When produced by macro / `comptime` / `@derive` / desugar expansion, the invocation/trigger span.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expansion_call_span: Option<Span>,
    /// Parent expansion `NodeId` for nested macro expansions.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expansion_parent: Option<NodeId>,
    /// Structured frontend desugaring/expansion origin so diagnostics report user-authored syntax.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub desugar_origin: Option<DesugarOrigin>,
}

/// Unique key attributing a verified safety proof to an exact AST operation AND (when generic)
/// concrete instantiation.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ProofKey {
    pub node_id: NodeId,
    /// Empty string for non-generic or polymorphically valid proofs;
    /// concrete monomorphized function name when the proof depends on concrete type arguments.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub inst: String,
}

impl ProofKey {
    #[inline]
    pub fn poly(node_id: NodeId) -> Self {
        Self {
            node_id,
            inst: String::new(),
        }
    }

    #[inline]
    pub fn for_inst(node_id: NodeId, inst: impl Into<String>) -> Self {
        Self {
            node_id,
            inst: inst.into(),
        }
    }
}

/// Sound proof attribution set keyed by `(NodeId, Option<instantiation>)`.
/// Rejects `NodeId::DUMMY` on both insert and query (fail-closed).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofSet {
    #[serde(default)]
    pub keys: BTreeSet<ProofKey>,
}

impl ProofSet {
    pub const fn new() -> Self {
        Self {
            keys: BTreeSet::new(),
        }
    }

    /// Record a proof valid for `node_id` unconditionally (non-generic function or polymorphic proof).
    #[inline]
    pub fn insert_poly(&mut self, node_id: NodeId) -> bool {
        if !node_id.is_valid() {
            return false;
        }
        self.keys.insert(ProofKey::poly(node_id))
    }

    /// Record a proof valid ONLY for a specific concrete generic instantiation `inst`.
    #[inline]
    pub fn insert_inst(&mut self, node_id: NodeId, inst: impl Into<String>) -> bool {
        if !node_id.is_valid() {
            return false;
        }
        self.keys.insert(ProofKey::for_inst(node_id, inst))
    }

    #[inline]
    pub fn insert_key(&mut self, key: ProofKey) -> bool {
        if !key.node_id.is_valid() {
            return false;
        }
        self.keys.insert(key)
    }

    /// Query whether `node_id` has a valid proof in context `inst` (e.g., current concrete function name).
    #[inline]
    pub fn contains_for(&self, node_id: NodeId, inst: Option<&str>) -> bool {
        if !node_id.is_valid() {
            return false;
        }
        if self.keys.contains(&ProofKey::poly(node_id)) {
            return true;
        }
        if let Some(inst_name) = inst {
            if !inst_name.is_empty() {
                return self
                    .keys
                    .contains(&ProofKey::for_inst(node_id, inst_name));
            }
        }
        false
    }

    /// Returns true if `node_id` has any recorded proof (polymorphic or instantiation-specific).
    #[inline]
    pub fn contains_any_inst(&self, node_id: NodeId) -> bool {
        if !node_id.is_valid() {
            return false;
        }
        self.keys
            .range(ProofKey::poly(node_id)..)
            .next()
            .is_some_and(|k| k.node_id == node_id)
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.keys.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }

    pub fn iter(&self) -> std::collections::btree_set::Iter<'_, ProofKey> {
        self.keys.iter()
    }

    pub fn extend_from(&mut self, other: ProofSet) {
        self.keys.extend(other.keys);
    }

    /// Remap every `NodeId` through `map` (dropping entries not found in `map`, fail-closed).
    pub fn remap_ids(&self, map: &BTreeMap<NodeId, NodeId>) -> ProofSet {
        let mut out = ProofSet::new();
        for k in &self.keys {
            if let Some(&new_id) = map.get(&k.node_id) {
                if new_id.is_valid() {
                    out.keys.insert(ProofKey {
                        node_id: new_id,
                        inst: k.inst.clone(),
                    });
                }
            }
        }
        out
    }

    /// Remap item-local ordinals (`NodeId(idx + 1)`) back to live AST `NodeId`s.
    pub fn reanchor_from_ordinals(&self, live_ids: &[NodeId]) -> Option<ProofSet> {
        let mut out = ProofSet::new();
        for k in &self.keys {
            let idx = k.node_id.0.checked_sub(1)? as usize;
            let live = *live_ids.get(idx)?;
            if !live.is_valid() {
                return None;
            }
            out.keys.insert(ProofKey {
                node_id: live,
                inst: k.inst.clone(),
            });
        }
        Some(out)
    }

    /// Count proofs whose `NodeId` maps to a source `Span` inside `(file_id, start..=end)`.
    pub fn count_in_span_range(
        &self,
        node_spans: &BTreeMap<NodeId, Span>,
        file_id: u32,
        start: usize,
        end: usize,
    ) -> usize {
        let mut seen: BTreeSet<NodeId> = BTreeSet::new();
        for k in &self.keys {
            if let Some(sp) = node_spans.get(&k.node_id) {
                if sp.file_id == file_id && sp.start >= start && sp.start <= end {
                    seen.insert(k.node_id);
                }
            }
        }
        seen.len()
    }
}

struct NodeIdAssigner {
    next: u32,
    preserve_existing: bool,
    old_prov: BTreeMap<NodeId, NodeProvenance>,
    new_prov: BTreeMap<NodeId, NodeProvenance>,
    active_expansion_call_span: Option<Span>,
    active_expansion_parent: Option<NodeId>,
    active_desugar_origin: Option<DesugarOrigin>,
}

impl NodeIdAssigner {
    fn new(old_prov: BTreeMap<NodeId, NodeProvenance>) -> Self {
        Self {
            next: 1,
            preserve_existing: false,
            old_prov,
            new_prov: BTreeMap::new(),
            active_expansion_call_span: None,
            active_expansion_parent: None,
            active_desugar_origin: None,
        }
    }

    fn alloc(&mut self, prev_id: NodeId, span: Span) -> NodeId {
        if self.preserve_existing && prev_id.is_valid() {
            if let Some(prev) = self.old_prov.get(&prev_id) {
                self.new_prov.insert(prev_id, prev.clone());
            }
            return prev_id;
        }
        let id = NodeId(self.next);
        self.next = self.next.checked_add(1).expect("AST NodeId overflow (> u32::MAX)");
        if let Some(call_span) = self.active_expansion_call_span {
            self.new_prov.insert(
                id,
                NodeProvenance {
                    origin_span: span,
                    expansion_call_span: Some(call_span),
                    expansion_parent: self.active_expansion_parent,
                    desugar_origin: self.active_desugar_origin,
                },
            );
        } else if prev_id.is_valid() {
            if let Some(prev) = self.old_prov.get(&prev_id) {
                self.new_prov.insert(id, prev.clone());
            }
        }
        id
    }

    fn visit_attrs(&mut self, attrs: &mut [Attr]) {
        for a in attrs {
            for arg in &mut a.args {
                self.visit_expr(&mut arg.value);
            }
        }
    }

    fn visit_type_expr(&mut self, ty: &mut TypeExpr) {
        match ty {
            TypeExpr::Named { args, .. } | TypeExpr::Dyn { args, .. } => {
                for a in args {
                    self.visit_type_expr(a);
                }
            }
            TypeExpr::Tuple(ts, _) => {
                for t in ts {
                    self.visit_type_expr(t);
                }
            }
            TypeExpr::Array { elem, .. } => self.visit_type_expr(elem),
            TypeExpr::Fn { params, ret, contract, .. } => {
                for p in params {
                    self.visit_type_expr(p);
                }
                if let Some(r) = ret {
                    self.visit_type_expr(r);
                }
                if let Some(c) = contract {
                    for req in &mut c.requires {
                        self.visit_expr(req);
                    }
                    for ens in &mut c.ensures {
                        self.visit_expr(ens);
                    }
                }
            }
        }
    }

    fn visit_params(&mut self, params: &mut [ParamDecl]) {
        for p in params {
            self.visit_type_expr(&mut p.ty);
            if let Some(pred) = &mut p.predicate {
                self.visit_expr(pred);
            }
            if let Some(def) = &mut p.default {
                self.visit_expr(def);
            }
        }
    }

    fn visit_fields(&mut self, fields: &mut [FieldDecl]) {
        for f in fields {
            self.visit_attrs(&mut f.attrs);
            self.visit_type_expr(&mut f.ty);
            if let Some(pred) = &mut f.predicate {
                self.visit_expr(pred);
            }
            if let Some(def) = &mut f.default {
                self.visit_expr(def);
            }
        }
    }

    fn visit_fn(&mut self, f: &mut FnDecl) {
        self.visit_attrs(&mut f.attrs);
        for (_, w) in &mut f.type_param_where {
            self.visit_expr(w);
        }
        self.visit_params(&mut f.params);
        if let Some(rt) = &mut f.ret_ty {
            self.visit_type_expr(rt);
        }
        for r in &mut f.requires {
            self.visit_expr(r);
        }
        for e in &mut f.ensures {
            self.visit_expr(e);
        }
        for d in &mut f.decreases {
            self.visit_expr(d);
        }
        self.visit_block(&mut f.body);
    }

    fn visit_item(&mut self, item: &mut Item) {
        match item {
            Item::Import { .. } => {}
            Item::Macro(m) => {
                self.visit_attrs(&mut m.attrs);
                self.visit_expr(&mut m.body);
            }
            Item::AttrDecl(a) => {
                self.visit_attrs(&mut a.attrs);
                self.visit_params(&mut a.params);
            }
            Item::ComptimeBlock(b) => self.visit_block(b),
            Item::MacroCall { args, .. } => {
                for a in args {
                    self.visit_expr(a);
                }
            }
            Item::TypeAlias(t) => {
                self.visit_attrs(&mut t.attrs);
                self.visit_type_expr(&mut t.base);
                for (_, w) in &mut t.type_param_where {
                    self.visit_expr(w);
                }
                if let Some(pred) = &mut t.predicate {
                    self.visit_expr(pred);
                }
            }
            Item::Record(r) => {
                self.visit_attrs(&mut r.attrs);
                for (_, w) in &mut r.type_param_where {
                    self.visit_expr(w);
                }
                self.visit_fields(&mut r.fields);
                for w in &mut r.where_clauses {
                    self.visit_expr(w);
                }
            }
            Item::Enum(e) => {
                self.visit_attrs(&mut e.attrs);
                for (_, w) in &mut e.type_param_where {
                    self.visit_expr(w);
                }
                for v in &mut e.variants {
                    self.visit_fields(&mut v.fields);
                    if let Some(pred) = &mut v.predicate {
                        self.visit_expr(pred);
                    }
                }
            }
            Item::Interface(i) => {
                self.visit_attrs(&mut i.attrs);
                for (_, w) in &mut i.type_param_where {
                    self.visit_expr(w);
                }
                for m in &mut i.methods {
                    self.visit_attrs(&mut m.attrs);
                    for (_, w) in &mut m.type_param_where {
                        self.visit_expr(w);
                    }
                    self.visit_params(&mut m.params);
                    for r in &mut m.requires {
                        self.visit_expr(r);
                    }
                    for e in &mut m.ensures {
                        self.visit_expr(e);
                    }
                    if let Some(b) = &mut m.default_body {
                        self.visit_block(b);
                    }
                }
            }
            Item::Impl(imp) => {
                self.visit_attrs(&mut imp.attrs);
                for (_, w) in &mut imp.type_param_where {
                    self.visit_expr(w);
                }
                for m in &mut imp.methods {
                    self.visit_fn(m);
                }
            }
            Item::Fn(f) => self.visit_fn(f),
            Item::ExternFn(ef) => {
                self.visit_attrs(&mut ef.attrs);
                self.visit_params(&mut ef.params);
            }
            Item::Bitfield(bf) => {
                self.visit_attrs(&mut bf.attrs);
                for f in &mut bf.fields {
                    if let Some(pred) = &mut f.predicate {
                        self.visit_expr(pred);
                    }
                    if let Some(def) = &mut f.default {
                        self.visit_expr(def);
                    }
                }
            }
            Item::Union(u) => {
                self.visit_attrs(&mut u.attrs);
                self.visit_fields(&mut u.fields);
            }
            Item::Const(c) => {
                self.visit_attrs(&mut c.attrs);
                self.visit_expr(&mut c.value);
            }
        }
    }

    fn visit_block(&mut self, blk: &mut Block) {
        for s in &mut blk.stmts {
            self.visit_stmt(s);
        }
        if let Some(tail) = &mut blk.tail {
            self.visit_expr(tail);
        }
    }

    fn visit_stmt(&mut self, stmt: &mut Stmt) {
        match stmt {
            Stmt::Let { ty, value, .. } => {
                if let Some(t) = ty {
                    self.visit_type_expr(t);
                }
                self.visit_expr(value);
            }
            Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. } => self.visit_expr(value),
            Stmt::Assign {
                id,
                target,
                value,
                span,
                ..
            } => {
                *id = self.alloc(*id, *span);
                self.visit_expr(target);
                self.visit_expr(value);
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    self.visit_expr(v);
                }
            }
            Stmt::Assert { cond, proof, .. } => {
                self.visit_expr(cond);
                if let Some(p) = proof {
                    self.visit_block(p);
                }
            }
            Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => self.visit_block(body),
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
                ..
            } => {
                self.visit_expr(cond);
                for inv in invariants {
                    self.visit_expr(inv);
                }
                if let Some(dec) = decreases {
                    self.visit_expr(dec);
                }
                self.visit_block(body);
            }
            Stmt::For {
                iter,
                step,
                invariants,
                decreases,
                body,
                ..
            } => {
                self.visit_expr(iter);
                if let Some(st) = step {
                    self.visit_expr(st);
                }
                for inv in invariants {
                    self.visit_expr(inv);
                }
                if let Some(dec) = decreases {
                    self.visit_expr(dec);
                }
                self.visit_block(body);
            }
            Stmt::Break { value, .. } => {
                if let Some(v) = value {
                    self.visit_expr(v);
                }
            }
            Stmt::Continue { .. } => {}
            Stmt::Expr { expr, .. } => self.visit_expr(expr),
        }
    }

    fn visit_expr(&mut self, expr: &mut Expr) {
        expr.id = self.alloc(expr.id, expr.span);
        match &mut expr.kind {
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::CStr(_)
            | ExprKind::ByteStr(_)
            | ExprKind::Ident(_)
            | ExprKind::UnitValue { .. } => {}
            ExprKind::Binary { left, right, .. } => {
                self.visit_expr(left);
                self.visit_expr(right);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::GenericInst { expr: inner, .. }
            | ExprKind::Field { target: inner, .. }
            | ExprKind::TupleIndex { target: inner, .. }
            | ExprKind::Try(inner)
            | ExprKind::ArrayRepeat { value: inner, .. }
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::TryCast { expr: inner, .. }
            | ExprKind::Await(inner)
            | ExprKind::Old(inner)
            | ExprKind::MatchPred { scrutinee: inner, .. } => self.visit_expr(inner),
            ExprKind::Call { callee, args } => {
                self.visit_expr(callee);
                for a in args {
                    self.visit_expr(&mut a.value);
                }
            }
            ExprKind::Index { target, index } => {
                self.visit_expr(target);
                self.visit_expr(index);
            }
            ExprKind::Range { start, end } => {
                self.visit_expr(start);
                self.visit_expr(end);
            }
            ExprKind::Lambda { body, .. } => self.visit_expr(body),
            ExprKind::RecordLit { fields, .. } => {
                for (_, v) in fields {
                    self.visit_expr(v);
                }
            }
            ExprKind::RecordUpdate { base, fields, .. } => {
                self.visit_expr(base);
                for (_, v) in fields {
                    self.visit_expr(v);
                }
            }
            ExprKind::Tuple(es) | ExprKind::List(es) => {
                for e in es {
                    self.visit_expr(e);
                }
            }
            ExprKind::Unsafe(b)
            | ExprKind::Wrapping(b)
            | ExprKind::Comptime(b)
            | ExprKind::QuoteExpr(b)
            | ExprKind::Block(b) => self.visit_block(b),
            ExprKind::ComptimeIf {
                cond,
                then_block,
                else_branch,
            }
            | ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.visit_expr(cond);
                self.visit_block(then_block);
                if let Some(eb) = else_branch {
                    self.visit_expr(eb);
                }
            }
            ExprKind::ComptimeFor { iter, body, .. } => {
                self.visit_expr(iter);
                self.visit_block(body);
            }
            ExprKind::MacroCall { args, .. } => {
                for a in args {
                    self.visit_expr(a);
                }
            }
            ExprKind::QuoteItems(items) => {
                for it in items {
                    self.visit_item(it);
                }
            }
            ExprKind::QuoteMatchArms(arms) => {
                for arm in arms {
                    if let Some(g) = &mut arm.guard {
                        self.visit_expr(g);
                    }
                    self.visit_expr(&mut arm.body);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.visit_expr(scrutinee);
                for arm in arms {
                    if let Some(g) = &mut arm.guard {
                        self.visit_expr(g);
                    }
                    self.visit_expr(&mut arm.body);
                }
            }
            ExprKind::Quantifier {
                triggers,
                lo,
                hi,
                body,
                ..
            } => {
                for t in triggers {
                    self.visit_expr(t);
                }
                self.visit_expr(lo);
                self.visit_expr(hi);
                self.visit_expr(body);
            }
        }
    }
}

/// Deterministically assigns globally unique, non-zero `NodeId`s to every `Expr` and `Stmt::Assign`
/// across `program`, preserving existing `NodeProvenance` entries.
pub fn assign_node_ids(program: &mut Program) {
    let old_prov = std::mem::take(&mut program.node_provenance);
    let mut assigner = NodeIdAssigner::new(old_prov);
    for item in &mut program.items {
        assigner.visit_item(item);
    }
    for item in &mut program.comptime_items {
        assigner.visit_item(item);
    }
    program.node_provenance = assigner.new_prov;
}

/// Assigns fresh non-zero `NodeId`s ONLY to nodes currently carrying `NodeId::DUMMY`,
/// preserving every existing valid `NodeId` (and its `NodeProvenance` / `VerifiedHir` keys).
pub fn assign_missing_node_ids(program: &mut Program) {
    let mut max_id = 0u32;
    for item in &program.items {
        for id in collect_item_node_ids(item) {
            max_id = max_id.max(id.0);
        }
    }
    for item in &program.comptime_items {
        for id in collect_item_node_ids(item) {
            max_id = max_id.max(id.0);
        }
    }
    let old_prov = std::mem::take(&mut program.node_provenance);
    let mut assigner = NodeIdAssigner {
        next: max_id.checked_add(1).expect("AST NodeId overflow"),
        preserve_existing: true,
        old_prov,
        new_prov: BTreeMap::new(),
        active_expansion_call_span: None,
        active_expansion_parent: None,
        active_desugar_origin: None,
    };
    for item in &mut program.items {
        assigner.visit_item(item);
    }
    for item in &mut program.comptime_items {
        assigner.visit_item(item);
    }
    program.node_provenance = assigner.new_prov;
}

/// Deterministically renumbers `NodeId`s within a single `FnDecl` starting at `NodeId(1)`.
/// Used when checking structural AST identity of a function parsed in isolation against a
/// function loaded as part of a larger multi-file `Program`.
pub fn normalize_fn_node_ids(f: &mut FnDecl) {
    let mut assigner = NodeIdAssigner::new(BTreeMap::new());
    assigner.visit_fn(f);
}

/// Tags every `Expr` and `Stmt::Assign` inside an expanded `Expr` with fresh provenance markers
/// under `call_span` (used by macro / `comptime` expansion before final `assign_node_ids`).
pub fn mark_expanded_expr_provenance(
    expr: &mut Expr,
    call_span: Span,
    parent: Option<NodeId>,
    prov_out: &mut BTreeMap<NodeId, NodeProvenance>,
    next_temp_id: &mut u32,
) {
    mark_desugared_expr_provenance(
        expr,
        call_span,
        parent,
        Some(DesugarOrigin::MacroExpansion),
        prov_out,
        next_temp_id,
    );
}

/// Tags every `Expr` and `Stmt::Assign` inside a desugared/expanded `Expr` with an explicit `DesugarOrigin`.
pub fn mark_desugared_expr_provenance(
    expr: &mut Expr,
    call_span: Span,
    parent: Option<NodeId>,
    origin: Option<DesugarOrigin>,
    prov_out: &mut BTreeMap<NodeId, NodeProvenance>,
    next_temp_id: &mut u32,
) {
    let mut assigner = NodeIdAssigner {
        next: *next_temp_id,
        preserve_existing: false,
        old_prov: BTreeMap::new(),
        new_prov: BTreeMap::new(),
        active_expansion_call_span: Some(call_span),
        active_expansion_parent: parent,
        active_desugar_origin: origin,
    };
    assigner.visit_expr(expr);
    *next_temp_id = assigner.next;
    prov_out.extend(assigner.new_prov);
}

/// Tags every `Expr` and `Stmt::Assign` inside expanded `Item`s with fresh provenance markers
/// under `call_span` (used by top-level macro / `comptime` / `@derive` expansion).
pub fn mark_expanded_items_provenance(
    items: &mut [Item],
    call_span: Span,
    parent: Option<NodeId>,
    prov_out: &mut BTreeMap<NodeId, NodeProvenance>,
    next_temp_id: &mut u32,
) {
    let mut assigner = NodeIdAssigner {
        next: *next_temp_id,
        preserve_existing: false,
        old_prov: BTreeMap::new(),
        new_prov: BTreeMap::new(),
        active_expansion_call_span: Some(call_span),
        active_expansion_parent: parent,
        active_desugar_origin: Some(DesugarOrigin::MacroExpansion),
    };
    for it in items {
        assigner.visit_item(it);
    }
    *next_temp_id = assigner.next;
    prov_out.extend(assigner.new_prov);
}

struct NodeIdCollector {
    ids: Vec<(NodeId, Span)>,
}

impl NodeIdCollector {
    fn visit_attrs(&mut self, attrs: &[Attr]) {
        for a in attrs {
            for arg in &a.args {
                self.visit_expr(&arg.value);
            }
        }
    }

    fn visit_type_expr(&mut self, ty: &TypeExpr) {
        match ty {
            TypeExpr::Named { args, .. } | TypeExpr::Dyn { args, .. } => {
                for a in args {
                    self.visit_type_expr(a);
                }
            }
            TypeExpr::Tuple(ts, _) => {
                for t in ts {
                    self.visit_type_expr(t);
                }
            }
            TypeExpr::Array { elem, .. } => self.visit_type_expr(elem),
            TypeExpr::Fn { params, ret, contract, .. } => {
                for p in params {
                    self.visit_type_expr(p);
                }
                if let Some(r) = ret {
                    self.visit_type_expr(r);
                }
                if let Some(c) = contract {
                    for req in &c.requires {
                        self.visit_expr(req);
                    }
                    for ens in &c.ensures {
                        self.visit_expr(ens);
                    }
                }
            }
        }
    }

    fn visit_params(&mut self, params: &[ParamDecl]) {
        for p in params {
            self.visit_type_expr(&p.ty);
            if let Some(pred) = &p.predicate {
                self.visit_expr(pred);
            }
            if let Some(def) = &p.default {
                self.visit_expr(def);
            }
        }
    }

    fn visit_fields(&mut self, fields: &[FieldDecl]) {
        for f in fields {
            self.visit_attrs(&f.attrs);
            self.visit_type_expr(&f.ty);
            if let Some(pred) = &f.predicate {
                self.visit_expr(pred);
            }
            if let Some(def) = &f.default {
                self.visit_expr(def);
            }
        }
    }

    fn visit_fn(&mut self, f: &FnDecl) {
        self.visit_attrs(&f.attrs);
        for (_, w) in &f.type_param_where {
            self.visit_expr(w);
        }
        self.visit_params(&f.params);
        if let Some(rt) = &f.ret_ty {
            self.visit_type_expr(rt);
        }
        for r in &f.requires {
            self.visit_expr(r);
        }
        for e in &f.ensures {
            self.visit_expr(e);
        }
        for d in &f.decreases {
            self.visit_expr(d);
        }
        self.visit_block(&f.body);
    }

    fn visit_item(&mut self, item: &Item) {
        match item {
            Item::Import { .. } => {}
            Item::Macro(m) => {
                self.visit_attrs(&m.attrs);
                self.visit_expr(&m.body);
            }
            Item::AttrDecl(a) => {
                self.visit_attrs(&a.attrs);
                self.visit_params(&a.params);
            }
            Item::ComptimeBlock(b) => self.visit_block(b),
            Item::MacroCall { args, .. } => {
                for a in args {
                    self.visit_expr(a);
                }
            }
            Item::TypeAlias(t) => {
                self.visit_attrs(&t.attrs);
                self.visit_type_expr(&t.base);
                for (_, w) in &t.type_param_where {
                    self.visit_expr(w);
                }
                if let Some(pred) = &t.predicate {
                    self.visit_expr(pred);
                }
            }
            Item::Record(r) => {
                self.visit_attrs(&r.attrs);
                for (_, w) in &r.type_param_where {
                    self.visit_expr(w);
                }
                self.visit_fields(&r.fields);
                for w in &r.where_clauses {
                    self.visit_expr(w);
                }
            }
            Item::Enum(e) => {
                self.visit_attrs(&e.attrs);
                for (_, w) in &e.type_param_where {
                    self.visit_expr(w);
                }
                for v in &e.variants {
                    self.visit_fields(&v.fields);
                    if let Some(pred) = &v.predicate {
                        self.visit_expr(pred);
                    }
                }
            }
            Item::Interface(i) => {
                self.visit_attrs(&i.attrs);
                for (_, w) in &i.type_param_where {
                    self.visit_expr(w);
                }
                for m in &i.methods {
                    self.visit_attrs(&m.attrs);
                    for (_, w) in &m.type_param_where {
                        self.visit_expr(w);
                    }
                    self.visit_params(&m.params);
                    for r in &m.requires {
                        self.visit_expr(r);
                    }
                    for e in &m.ensures {
                        self.visit_expr(e);
                    }
                    if let Some(b) = &m.default_body {
                        self.visit_block(b);
                    }
                }
            }
            Item::Impl(imp) => {
                self.visit_attrs(&imp.attrs);
                for (_, w) in &imp.type_param_where {
                    self.visit_expr(w);
                }
                for m in &imp.methods {
                    self.visit_fn(m);
                }
            }
            Item::Fn(f) => self.visit_fn(f),
            Item::ExternFn(ef) => {
                self.visit_attrs(&ef.attrs);
                self.visit_params(&ef.params);
            }
            Item::Bitfield(bf) => {
                self.visit_attrs(&bf.attrs);
                for f in &bf.fields {
                    if let Some(pred) = &f.predicate {
                        self.visit_expr(pred);
                    }
                    if let Some(def) = &f.default {
                        self.visit_expr(def);
                    }
                }
            }
            Item::Union(u) => {
                self.visit_attrs(&u.attrs);
                self.visit_fields(&u.fields);
            }
            Item::Const(c) => {
                self.visit_attrs(&c.attrs);
                self.visit_expr(&c.value);
            }
        }
    }

    fn visit_block(&mut self, blk: &Block) {
        for s in &blk.stmts {
            self.visit_stmt(s);
        }
        if let Some(tail) = &blk.tail {
            self.visit_expr(tail);
        }
    }

    fn visit_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Let { ty, value, .. } => {
                if let Some(t) = ty {
                    self.visit_type_expr(t);
                }
                self.visit_expr(value);
            }
            Stmt::LetTuple { value, .. }
            | Stmt::LetRecord { value, .. } => self.visit_expr(value),
            Stmt::Assign {
                id,
                target,
                value,
                span,
                ..
            } => {
                self.ids.push((*id, *span));
                self.visit_expr(target);
                self.visit_expr(value);
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    self.visit_expr(v);
                }
            }
            Stmt::Assert { cond, proof, .. } => {
                self.visit_expr(cond);
                if let Some(p) = proof {
                    self.visit_block(p);
                }
            }
            Stmt::Phase { body, .. }
            | Stmt::Defer { body, .. }
            | Stmt::Ghost { body, .. } => self.visit_block(body),
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
                ..
            } => {
                self.visit_expr(cond);
                for inv in invariants {
                    self.visit_expr(inv);
                }
                if let Some(dec) = decreases {
                    self.visit_expr(dec);
                }
                self.visit_block(body);
            }
            Stmt::For {
                iter,
                step,
                invariants,
                decreases,
                body,
                ..
            } => {
                self.visit_expr(iter);
                if let Some(st) = step {
                    self.visit_expr(st);
                }
                for inv in invariants {
                    self.visit_expr(inv);
                }
                if let Some(dec) = decreases {
                    self.visit_expr(dec);
                }
                self.visit_block(body);
            }
            Stmt::Break { value, .. } => {
                if let Some(v) = value {
                    self.visit_expr(v);
                }
            }
            Stmt::Continue { .. } => {}
            Stmt::Expr { expr, .. } => self.visit_expr(expr),
        }
    }

    fn visit_expr(&mut self, expr: &Expr) {
        self.ids.push((expr.id, expr.span));
        match &expr.kind {
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::CStr(_)
            | ExprKind::ByteStr(_)
            | ExprKind::Ident(_)
            | ExprKind::UnitValue { .. } => {}
            ExprKind::Binary { left, right, .. } => {
                self.visit_expr(left);
                self.visit_expr(right);
            }
            ExprKind::Unary { expr: inner, .. }
            | ExprKind::GenericInst { expr: inner, .. }
            | ExprKind::Field { target: inner, .. }
            | ExprKind::TupleIndex { target: inner, .. }
            | ExprKind::Try(inner)
            | ExprKind::ArrayRepeat { value: inner, .. }
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::TryCast { expr: inner, .. }
            | ExprKind::Await(inner)
            | ExprKind::Old(inner)
            | ExprKind::MatchPred { scrutinee: inner, .. } => self.visit_expr(inner),
            ExprKind::Call { callee, args } => {
                self.visit_expr(callee);
                for a in args {
                    self.visit_expr(&a.value);
                }
            }
            ExprKind::Index { target, index } => {
                self.visit_expr(target);
                self.visit_expr(index);
            }
            ExprKind::Range { start, end } => {
                self.visit_expr(start);
                self.visit_expr(end);
            }
            ExprKind::Lambda { body, .. } => self.visit_expr(body),
            ExprKind::RecordLit { fields, .. } => {
                for (_, v) in fields {
                    self.visit_expr(v);
                }
            }
            ExprKind::RecordUpdate { base, fields, .. } => {
                self.visit_expr(base);
                for (_, v) in fields {
                    self.visit_expr(v);
                }
            }
            ExprKind::Tuple(es) | ExprKind::List(es) => {
                for e in es {
                    self.visit_expr(e);
                }
            }
            ExprKind::Unsafe(b)
            | ExprKind::Wrapping(b)
            | ExprKind::Comptime(b)
            | ExprKind::QuoteExpr(b)
            | ExprKind::Block(b) => self.visit_block(b),
            ExprKind::ComptimeIf {
                cond,
                then_block,
                else_branch,
            }
            | ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.visit_expr(cond);
                self.visit_block(then_block);
                if let Some(eb) = else_branch {
                    self.visit_expr(eb);
                }
            }
            ExprKind::ComptimeFor { iter, body, .. } => {
                self.visit_expr(iter);
                self.visit_block(body);
            }
            ExprKind::MacroCall { args, .. } => {
                for a in args {
                    self.visit_expr(a);
                }
            }
            ExprKind::QuoteItems(items) => {
                for it in items {
                    self.visit_item(it);
                }
            }
            ExprKind::QuoteMatchArms(arms) => {
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        self.visit_expr(g);
                    }
                    self.visit_expr(&arm.body);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.visit_expr(scrutinee);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        self.visit_expr(g);
                    }
                    self.visit_expr(&arm.body);
                }
            }
            ExprKind::Quantifier {
                triggers,
                lo,
                hi,
                body,
                ..
            } => {
                for t in triggers {
                    self.visit_expr(t);
                }
                self.visit_expr(lo);
                self.visit_expr(hi);
                self.visit_expr(body);
            }
        }
    }
}

/// Collects all `NodeId`s inside `item` in exact deterministic pre-order (matching `assign_node_ids`).
/// Used by per-function verification caching to relativize and re-anchor proofs across edits.
pub fn collect_item_node_ids(item: &Item) -> Vec<NodeId> {
    let mut c = NodeIdCollector { ids: Vec::new() };
    c.visit_item(item);
    c.ids.into_iter().map(|(id, _)| id).collect()
}

/// Collects a `NodeId -> Span` lookup table across `program` for diagnostics, CLI summaries, and LSP.
pub fn collect_program_node_spans(program: &Program) -> BTreeMap<NodeId, Span> {
    let mut c = NodeIdCollector { ids: Vec::new() };
    for item in &program.items {
        c.visit_item(item);
    }
    let mut out = BTreeMap::new();
    for (id, span) in c.ids {
        if id.is_valid() {
            out.insert(id, span);
        }
    }
    out
}
