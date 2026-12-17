//! Stable per-AST-node identity (`NodeId`), macro/comptime expansion provenance (`NodeProvenance`),
//! and sound proof attribution keys (`ProofKey`, `ProofSet`).
//!
//! Every expression (`Expr`) and assignment statement (`Stmt::Assign`) in a parsed/expanded
//! `Program` receives a deterministic, unique, non-zero `NodeId` within that compilation.
//! Synthetic nodes created after verification default to `NodeId::DUMMY` (`NodeId(0)`), which
//! NEVER matches any `ProofKey` (fail-closed by construction).

use crate::ast::*;
use crate::ast_visit::{AstMutVisitor, AstVisitor, walk_expr, walk_expr_mut, walk_stmt, walk_stmt_mut};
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
}

impl AstMutVisitor for NodeIdAssigner {
    fn visit_stmt_mut(&mut self, stmt: &mut Stmt) {
        if let Stmt::Assign { id, span, .. } = stmt {
            *id = self.alloc(*id, *span);
        }
        walk_stmt_mut(self, stmt);
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        expr.id = self.alloc(expr.id, expr.span);
        walk_expr_mut(self, expr);
    }
}

/// Deterministically assigns globally unique, non-zero `NodeId`s to every `Expr` and `Stmt::Assign`
/// across `program`, preserving existing `NodeProvenance` entries.
pub fn assign_node_ids(program: &mut Program) {
    let old_prov = std::mem::take(&mut program.node_provenance);
    let mut assigner = NodeIdAssigner::new(old_prov);
    for item in &mut program.items {
        assigner.visit_item_mut(item);
    }
    for item in &mut program.comptime_items {
        assigner.visit_item_mut(item);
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
        assigner.visit_item_mut(item);
    }
    for item in &mut program.comptime_items {
        assigner.visit_item_mut(item);
    }
    program.node_provenance = assigner.new_prov;
}

/// Deterministically renumbers `NodeId`s within a single `FnDecl` starting at `NodeId(1)`.
/// Used when checking structural AST identity of a function parsed in isolation against a
/// function loaded as part of a larger multi-file `Program`.
pub fn normalize_fn_node_ids(f: &mut FnDecl) {
    let mut assigner = NodeIdAssigner::new(BTreeMap::new());
    assigner.visit_fn_mut(f);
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
    assigner.visit_expr_mut(expr);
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
        assigner.visit_item_mut(it);
    }
    *next_temp_id = assigner.next;
    prov_out.extend(assigner.new_prov);
}

struct NodeIdCollector {
    ids: Vec<(NodeId, Span)>,
}

impl<'ast> AstVisitor<'ast> for NodeIdCollector {
    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        if let Stmt::Assign { id, span, .. } = stmt {
            self.ids.push((*id, *span));
        }
        walk_stmt(self, stmt);
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        self.ids.push((expr.id, expr.span));
        walk_expr(self, expr);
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
    c.visit_program(program);
    let mut out = BTreeMap::new();
    for (id, span) in c.ids {
        if id.is_valid() {
            out.insert(id, span);
        }
    }
    out
}
