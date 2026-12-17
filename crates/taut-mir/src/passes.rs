use super::*;

/// Backward liveness & Last-Use Move pass over SSA basic blocks.
/// Conservatively bails out if `mf` contains any `MirInst::Unsupported` (incomplete MIR).
pub fn run_last_use_move_pass(
    mf: &mut MirFunction,
    non_movable: &BTreeSet<String>,
    dup_nodes: &BTreeSet<NodeId>,
) {
    let n = mf.blocks.len();
    if n == 0 || has_unsupported_inst(mf) || has_unsafe_mem_inst(mf) {
        mf.last_use_move_nodes.clear();
        return;
    }
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut gen_sets: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    let mut kill_sets: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    for (bi, bb) in mf.blocks.iter().enumerate() {
        for (target, _) in verify::terminator_edges(&bb.term) {
            succs[bi].push(target.0 as usize);
        }
        let mut killed = BTreeSet::new();
        for inst in &bb.insts {
            match inst {
                MirInst::LoadLocal { name, .. } | MirInst::AddrOfLocal { name, .. } => {
                    if !killed.contains(name) {
                        gen_sets[bi].insert(name.clone());
                    }
                }
                MirInst::StoreIndex { target, .. } => {
                    if !killed.contains(target) {
                        gen_sets[bi].insert(target.clone());
                    }
                }
                MirInst::StoreLocal { name, .. } | MirInst::DropLocal { name } => {
                    killed.insert(name.clone());
                }
                _ => {}
            }
        }
        kill_sets[bi] = killed;
    }

    let mut live_in: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    let mut live_out: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];
    let mut changed = true;
    while changed {
        changed = false;
        for bi in (0..n).rev() {
            let mut out = BTreeSet::new();
            for &s in &succs[bi] {
                if s < n {
                    out.extend(live_in[s].iter().cloned());
                }
            }
            let mut inn = gen_sets[bi].clone();
            for v in &out {
                if !kill_sets[bi].contains(v) {
                    inn.insert(v.clone());
                }
            }
            if out != live_out[bi] || inn != live_in[bi] {
                live_out[bi] = out;
                live_in[bi] = inn;
                changed = true;
            }
        }
    }

    let mut last_use_nodes = BTreeSet::new();
    for (bi, bb) in mf.blocks.iter_mut().enumerate() {
        let mut live = live_out[bi].clone();
        for inst in bb.insts.iter_mut().rev() {
            match inst {
                MirInst::StoreLocal { name, .. } | MirInst::DropLocal { name } => {
                    live.remove(name);
                }
                MirInst::StoreIndex { target, .. } => {
                    live.insert(target.clone());
                }
                MirInst::AddrOfLocal { name, .. } => {
                    live.insert(name.clone());
                }
                MirInst::LoadLocal { name, is_last_use_move, node_id, .. } => {
                    if !live.contains(name)
                        && node_id.is_valid()
                        && !non_movable.contains(name)
                        && !dup_nodes.contains(node_id)
                    {
                        *is_last_use_move = true;
                        last_use_nodes.insert(*node_id);
                    }
                    live.insert(name.clone());
                }
                _ => {}
            }
        }
    }
    mf.last_use_move_nodes = last_use_nodes;
}

/// SSA Constant Folding pass: folds pure integer arithmetic/comparison `BinOp`s on constant operands.
pub fn run_const_fold_pass(mf: &mut MirFunction) {
    let mut const_ints: BTreeMap<MirVal, i64> = BTreeMap::new();
    let mut folded = 0usize;
    for bb in &mut mf.blocks {
        for inst in &mut bb.insts {
            match inst {
                MirInst::ConstInt { dst, val } => {
                    const_ints.insert(*dst, *val);
                }
                MirInst::BinOp { dst, op, lhs, rhs, ty, .. } => {
                    if let (Some(&a), Some(&b)) = (const_ints.get(lhs), const_ints.get(rhs)) {
                        let dst_v = *dst;
                        let width = ty
                            .int_spec()
                            .or_else(|| mf.val_int_widths.get(&dst_v).copied());
                        let folded_inst = match op.as_str() {
                            "Add" | "+" | "Sub" | "-" | "Mul" | "*" => {
                                let norm_op = match op.as_str() {
                                    "Add" | "+" => "Add",
                                    "Sub" | "-" => "Sub",
                                    _ => "Mul",
                                };
                                // DEF-80: Respect unsigned & narrow integer bounds during constant
                                // folding so valid UInt64 MSB ops fold cleanly and out-of-range
                                // narrow/unsigned ops NEVER erase runtime overflow traps!
                                let val_opt: Option<i64> = match width {
                                    Some((64, false)) => {
                                        let (ua, ub) = (a as u64, b as u64);
                                        match norm_op {
                                            "Add" => ua.checked_add(ub).map(|v| v as i64),
                                            "Sub" => ua.checked_sub(ub).map(|v| v as i64),
                                            _ => ua.checked_mul(ub).map(|v| v as i64),
                                        }
                                    }
                                    Some((bits @ (8 | 16 | 32), false)) => {
                                        let hi = (1u128 << bits) - 1;
                                        let (ua, ub) = (a as u64 as u128, b as u64 as u128);
                                        let res = match norm_op {
                                            "Add" => Some(ua + ub),
                                            "Sub" => ua.checked_sub(ub),
                                            _ => Some(ua * ub),
                                        };
                                        res.filter(|&v| v <= hi).map(|v| v as i64)
                                    }
                                    Some((bits @ (8 | 16 | 32), true)) => {
                                        let lo = -(1i128 << (bits - 1));
                                        let hi = (1i128 << (bits - 1)) - 1;
                                        let res = match norm_op {
                                            "Add" => (a as i128) + (b as i128),
                                            "Sub" => (a as i128) - (b as i128),
                                            _ => (a as i128) * (b as i128),
                                        };
                                        if (lo..=hi).contains(&res) {
                                            Some(res as i64)
                                        } else {
                                            None
                                        }
                                    }
                                    _ => match norm_op {
                                        "Add" => a.checked_add(b),
                                        "Sub" => a.checked_sub(b),
                                        _ => a.checked_mul(b),
                                    },
                                };
                                val_opt.map(|v| MirInst::ConstInt { dst: dst_v, val: v })
                            }
                            "Div" | "/" if b != 0 => a.checked_div(b).map(|v| MirInst::ConstInt { dst: dst_v, val: v }),
                            "UDiv" if b != 0 => Some(MirInst::ConstInt { dst: dst_v, val: ((a as u64) / (b as u64)) as i64 }),
                            "Mod" | "%" if b != 0 => a.checked_rem(b).map(|v| MirInst::ConstInt { dst: dst_v, val: v }),
                            "UMod" if b != 0 => Some(MirInst::ConstInt { dst: dst_v, val: ((a as u64) % (b as u64)) as i64 }),
                            "UShr" if (0..64).contains(&b) => Some(MirInst::ConstInt { dst: dst_v, val: ((a as u64).wrapping_shr(b as u32)) as i64 }),
                            "Eq" | "==" => Some(MirInst::ConstBool { dst: dst_v, val: a == b }),
                            "Ne" | "!=" => Some(MirInst::ConstBool { dst: dst_v, val: a != b }),
                            "Lt" | "<" => Some(MirInst::ConstBool { dst: dst_v, val: a < b }),
                            "Le" | "<=" => Some(MirInst::ConstBool { dst: dst_v, val: a <= b }),
                            "Gt" | ">" => Some(MirInst::ConstBool { dst: dst_v, val: a > b }),
                            "Ge" | ">=" => Some(MirInst::ConstBool { dst: dst_v, val: a >= b }),
                            "ULt" => Some(MirInst::ConstBool { dst: dst_v, val: (a as u64) < (b as u64) }),
                            "ULe" => Some(MirInst::ConstBool { dst: dst_v, val: (a as u64) <= (b as u64) }),
                            "UGt" => Some(MirInst::ConstBool { dst: dst_v, val: (a as u64) > (b as u64) }),
                            "UGe" => Some(MirInst::ConstBool { dst: dst_v, val: (a as u64) >= (b as u64) }),
                            _ => None,
                        };
                        if let Some(new_inst) = folded_inst {
                            if let MirInst::ConstInt { val, .. } = new_inst {
                                const_ints.insert(dst_v, val);
                            }
                            *inst = new_inst;
                            folded += 1;
                        }
                    }
                }
                MirInst::CastInt { dst, operand, bits, signed } => {
                    if let Some(&a) = const_ints.get(operand) {
                        if let Ok(v) = eval_cast_int(a, *bits, *signed) {
                            let dst_v = *dst;
                            const_ints.insert(dst_v, v);
                            *inst = MirInst::ConstInt { dst: dst_v, val: v };
                            folded += 1;
                        }
                    }
                }
                _ => {}
            }
        }
    }
    mf.folded_constants = folded;
}

/// SSA Dead Code Elimination pass: removes unused pure `Const*` / `UnaryOp` / `BinOp` / `FieldLoad` instructions.
pub fn run_dce_pass(mf: &mut MirFunction) {
    let mut removed = 0usize;
    loop {
        let mut used: BTreeSet<MirVal> = BTreeSet::new();
        for bb in &mf.blocks {
            for inst in &bb.insts {
                for u in verify::inst_uses(inst) {
                    used.insert(u);
                }
            }
            match &bb.term {
                MirTerminator::Jump { args, .. } => {
                    for a in args {
                        used.insert(*a);
                    }
                }
                MirTerminator::Branch { cond, then_args, else_args, .. } => {
                    used.insert(*cond);
                    for a in then_args.iter().chain(else_args.iter()) {
                        used.insert(*a);
                    }
                }
                MirTerminator::Return(Some(v)) => {
                    used.insert(*v);
                }
                _ => {}
            }
        }
        // Keep ancestor values referenced by live `inout_move_out_loads` entries alive.
        for (dst, ancs) in &mf.inout_move_out_loads {
            if used.contains(dst) {
                for a in ancs {
                    used.insert(*a);
                }
            }
        }
        let mut pass_removed = 0usize;
        for bb in &mut mf.blocks {
            let before = bb.insts.len();
            bb.insts.retain(|inst| match inst {
                MirInst::ConstInt { dst, .. }
                | MirInst::ConstFloat { dst, .. }
                | MirInst::ConstBool { dst, .. }
                | MirInst::ConstText { dst, .. }
                | MirInst::ConstCStr { dst, .. }
                | MirInst::ConstUnit { dst }
                | MirInst::UnaryOp { dst, .. }
                | MirInst::BinOp { dst, .. }
                | MirInst::CastInt { dst, .. }
                | MirInst::FieldLoad { dst, .. }
                | MirInst::FieldStore { dst, .. } => used.contains(dst),
                _ => true,
            });
            pass_removed += before - bb.insts.len();
        }
        removed += pass_removed;
        if pass_removed == 0 {
            break;
        }
    }
    if !mf.inout_move_out_loads.is_empty() {
        let mut live_defs: BTreeSet<MirVal> = BTreeSet::new();
        for bb in &mf.blocks {
            for inst in &bb.insts {
                if let Some((d, _)) = crate::verify::inst_def(inst) {
                    live_defs.insert(d);
                }
            }
        }
        mf.inout_move_out_loads
            .retain(|dst, _| live_defs.contains(dst));
    }
    mf.dce_removed = removed;
}

/// FBIP (Functional But In-Place) Drop-Reuse Pairing pass.
/// Conservatively bails out if `mf` contains any `MirInst::Unsupported` (incomplete MIR).
pub fn run_fbip_reuse_pass(mf: &mut MirFunction) {
    if has_unsupported_inst(mf) || has_unsafe_mem_inst(mf) {
        mf.fbip_reuse_pairs.clear();
        return;
    }
    let mut local_record_ty: BTreeMap<String, String> = BTreeMap::new();
    for (pname, pty) in &mf.params {
        local_record_ty.insert(pname.clone(), pty.clone());
    }
    let mut val_record_ty: BTreeMap<MirVal, String> = BTreeMap::new();
    for bb in &mf.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AllocRecord { dst, record, .. } => {
                    val_record_ty.insert(*dst, record.clone());
                }
                MirInst::LoadLocal { dst, name, .. } => {
                    if let Some(rt) = local_record_ty.get(name) {
                        val_record_ty.insert(*dst, rt.clone());
                    }
                }
                MirInst::FieldStore { dst, target, .. } => {
                    if let Some(rt) = val_record_ty.get(target).cloned() {
                        val_record_ty.insert(*dst, rt);
                    }
                }
                MirInst::StoreLocal { name, val } => {
                    if let Some(rt) = val_record_ty.get(val) {
                        local_record_ty.insert(name.clone(), rt.clone());
                    }
                }
                _ => {}
            }
        }
    }
    let mut pairs = BTreeMap::new();
    for (bi, bb) in mf.blocks.iter_mut().enumerate() {
        let mut free_by_record: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for (ii, inst) in bb.insts.iter_mut().enumerate() {
            match inst {
                MirInst::LoadLocal { name, is_last_use_move: true, .. } => {
                    if let Some(rty) = local_record_ty.get(name) {
                        let q = free_by_record.entry(rty.clone()).or_default();
                        if !q.contains(name) {
                            q.push(name.clone());
                        }
                    }
                }
                MirInst::AllocRecord { record, stack_promoted: false, reuse_from, .. } => {
                    if let Some(q) = free_by_record.get_mut(record) {
                        if let Some(donor) = q.pop() {
                            *reuse_from = Some(donor.clone());
                            pairs.insert((bi, ii), donor);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    mf.fbip_reuse_pairs = pairs;
}

fn fmt_edge_args(args: &[MirVal]) -> String {
    if args.is_empty() {
        String::new()
    } else {
        let s: Vec<String> = args.iter().map(|a| format!("%{}", a.0)).collect();
        format!("({})", s.join(", "))
    }
}

/// Formats a `MirProgram` into human-readable MLIR-style block-argument SSA CFG text.
pub fn format_mir(mir: &MirProgram) -> String {
    let mut out = String::from("; Taut Unified Typed SSA/CFG MIR (taut-mir)\n\n");
    for f in &mir.functions {
        let mut tags = Vec::new();
        if f.is_arena { tags.push("@mem.arena"); }
        if f.is_fip { tags.push("@mem.fip"); }
        if f.is_no_heap_alloc { tags.push("@mem.no_heap"); }
        if f.is_no_cow { tags.push("@mem.no_cow"); }
        if f.is_checkfree { tags.push("@verify.checkfree"); }
        let tag_str = if tags.is_empty() { String::new() } else { format!(" [{}]", tags.join(", ")) };
        let ps: Vec<String> = f.params.iter().map(|(n, t)| format!("{}: {}", n, t)).collect();
        out.push_str(&format!(
            "fn {}({}) -> {}{} ; last_use_moves={} stack_promoted={}\n",
            f.name,
            ps.join(", "),
            f.ret_ty,
            tag_str,
            f.last_use_move_nodes.len(),
            f.stack_promoted_locals.len()
        ));
        for bb in &f.blocks {
            let bp_str = if bb.params.is_empty() {
                String::new()
            } else {
                let ps: Vec<String> = bb
                    .params
                    .iter()
                    .map(|p| format!("%{}: {}", p.val.0, p.ty.display_str()))
                    .collect();
                format!("({})", ps.join(", "))
            };
            out.push_str(&format!("  bb{}{} ({}):\n", bb.id.0, bp_str, bb.label));
            for inst in &bb.insts {
                match inst {
                    MirInst::ConstInt { dst, val } => out.push_str(&format!("    %{} = const.i64 {}\n", dst.0, val)),
                    MirInst::ConstFloat { dst, val } => out.push_str(&format!("    %{} = const.f64 {}\n", dst.0, val)),
                    MirInst::ConstBool { dst, val } => out.push_str(&format!("    %{} = const.bool {}\n", dst.0, val)),
                    MirInst::ConstText { dst, val } => out.push_str(&format!("    %{} = const.text {:?}\n", dst.0, val)),
                    MirInst::ConstCStr { dst, bytes } => out.push_str(&format!("    %{} = const.cstr len={}\n", dst.0, bytes.len())),
                    MirInst::ConstUnit { dst } => out.push_str(&format!("    %{} = const.unit\n", dst.0)),
                    MirInst::LoadLocal { dst, name, is_last_use_move, .. } => {
                        let op = if *is_last_use_move { "move.local" } else { "load.local" };
                        out.push_str(&format!("    %{} = {} ${}\n", dst.0, op, name));
                    }
                    MirInst::StoreLocal { name, val } => out.push_str(&format!("    store.local ${} = %{}\n", name, val.0)),
                    MirInst::UnaryOp { dst, op, operand, .. } => {
                        out.push_str(&format!("    %{} = unary.{} %{}\n", dst.0, op, operand.0));
                    }
                    MirInst::BinOp {
                        dst,
                        op,
                        lhs,
                        rhs,
                        proved_no_overflow,
                        proved_nonzero_div,
                        ..
                    } => {
                        let fl = match (*proved_no_overflow, *proved_nonzero_div) {
                            (true, true) => " nsw nz",
                            (true, false) => " nsw",
                            (false, true) => " nz",
                            (false, false) => "",
                        };
                        out.push_str(&format!("    %{} = binop.{}{} %{}, %{}\n", dst.0, op, fl, lhs.0, rhs.0));
                    }
                    MirInst::LoadIndex { dst, target, index, proved_in_bounds } => {
                        let fl = if *proved_in_bounds { " unchecked" } else { " checked" };
                        out.push_str(&format!("    %{} = idx.load{} %{}[%{}]\n", dst.0, fl, target.0, index.0));
                    }
                    MirInst::StoreIndex { target, index, val, proved_in_bounds } => {
                        let fl = if *proved_in_bounds { " unchecked" } else { " checked" };
                        out.push_str(&format!("    idx.store{} ${}[%{}] = %{}\n", fl, target, index.0, val.0));
                    }
                    MirInst::CastInt { dst, operand, bits, signed } => {
                        let pfx = if *signed { "i" } else { "u" };
                        out.push_str(&format!("    %{} = cast.{}{} %{}\n", dst.0, pfx, bits, operand.0));
                    }
                    MirInst::AllocRecord { dst, record, fields, stack_promoted, reuse_from } => {
                        let loc = if *stack_promoted {
                            "stack.alloca".to_string()
                        } else if let Some(donor) = reuse_from {
                            format!("reuse.rc(${})", donor)
                        } else {
                            "heap.rc".to_string()
                        };
                        let fs: Vec<String> = fields.iter().map(|(k, v)| format!("{}=%{}", k, v.0)).collect();
                        out.push_str(&format!("    %{} = alloc.{} {} {{ {} }}\n", dst.0, loc, record, fs.join(", ")));
                    }
                    MirInst::AllocEnum { dst, enum_name, variant, fields } => {
                        let fs: Vec<String> = fields.iter().map(|v| format!("%{}", v.0)).collect();
                        out.push_str(&format!("    %{} = enum.{}.{}({})\n", dst.0, enum_name, variant, fs.join(", ")));
                    }
                    MirInst::EnumTagEq { dst, target, variant } => {
                        out.push_str(&format!("    %{} = enum.is_tag %{} == {}\n", dst.0, target.0, variant));
                    }
                    MirInst::EnumFieldLoad { dst, target, index, .. } => {
                        out.push_str(&format!("    %{} = enum.field %{}.{}\n", dst.0, target.0, index));
                    }
                    MirInst::AllocTuple { dst, elems } => {
                        let es: Vec<String> = elems.iter().map(|v| format!("%{}", v.0)).collect();
                        out.push_str(&format!("    %{} = tuple ({})\n", dst.0, es.join(", ")));
                    }
                    MirInst::TupleLoad { dst, target, index, .. } => {
                        out.push_str(&format!("    %{} = tuple.get %{}.{}\n", dst.0, target.0, index));
                    }
                    MirInst::AllocList { dst, elems } => {
                        let es: Vec<String> = elems.iter().map(|v| format!("%{}", v.0)).collect();
                        out.push_str(&format!("    %{} = list [{}]\n", dst.0, es.join(", ")));
                    }
                    MirInst::FieldLoad { dst, target, field, .. } => out.push_str(&format!("    %{} = field %{}.{}\n", dst.0, target.0, field)),
                    MirInst::FieldStore { dst, target, field, val } => out.push_str(&format!("    %{} = field.set %{}.{} = %{}\n", dst.0, target.0, field, val.0)),
                    MirInst::Call { dst, callee, args, .. } => {
                        let av: Vec<String> = args.iter().map(|a| format!("%{}", a.0)).collect();
                        out.push_str(&format!("    %{} = call {}({})\n", dst.0, callee, av.join(", ")));
                    }
                    MirInst::MethodCall { dst, receiver, method, args, .. } => {
                        let av: Vec<String> = args.iter().map(|a| format!("%{}", a.0)).collect();
                        out.push_str(&format!("    %{} = mcall %{}.{}({})\n", dst.0, receiver.0, method, av.join(", ")));
                    }
                    MirInst::RcMove { var, .. } => out.push_str(&format!("    rc.move ${}\n", var)),
                    MirInst::DropLocal { name } => out.push_str(&format!("    drop.local ${}\n", name)),
                    MirInst::AddrOfLocal { dst, name, is_mut, width_bytes, signed, is_float } => {
                        let m = if *is_mut { ".mut" } else { "" };
                        let tag = if *is_float { "f" } else if *signed { "i" } else { "u" };
                        out.push_str(&format!(
                            "    %{} = addr_of_local{} ${} ({}{})\n",
                            dst.0,
                            m,
                            name,
                            tag,
                            (*width_bytes as u16) * 8
                        ));
                    }
                    MirInst::MemLoad { dst, ptr, width_bytes, signed, is_float, is_bool, volatile } => {
                        let vol = if *volatile { ".volatile" } else { "" };
                        let ty = if *is_bool {
                            "bool".to_string()
                        } else if *is_float {
                            format!("f{}", (*width_bytes as u16) * 8)
                        } else if *signed {
                            format!("i{}", (*width_bytes as u16) * 8)
                        } else {
                            format!("u{}", (*width_bytes as u16) * 8)
                        };
                        out.push_str(&format!("    %{} = mem.load{}.{} [%{}]\n", dst.0, vol, ty, ptr.0));
                    }
                    MirInst::MemStore { ptr, val, width_bytes, is_float, volatile } => {
                        let vol = if *volatile { ".volatile" } else { "" };
                        let ty = if *is_float {
                            format!("f{}", (*width_bytes as u16) * 8)
                        } else {
                            format!("b{}", (*width_bytes as u16) * 8)
                        };
                        out.push_str(&format!("    mem.store{}.{} [%{}] = %{}\n", vol, ty, ptr.0, val.0));
                    }
                    MirInst::Trap { reason } => out.push_str(&format!("    trap {:?}\n", reason)),
                    MirInst::Unsupported { dst, reason } => out.push_str(&format!("    %{} = unsupported {:?}\n", dst.0, reason)),
                }
            }
            match &bb.term {
                MirTerminator::Jump { target, args } => {
                    out.push_str(&format!("    br bb{}{}\n", target.0, fmt_edge_args(args)));
                }
                MirTerminator::Branch { cond, then_bb, then_args, else_bb, else_args } => {
                    out.push_str(&format!(
                        "    br_if %{}, bb{}{}, bb{}{}\n",
                        cond.0,
                        then_bb.0,
                        fmt_edge_args(then_args),
                        else_bb.0,
                        fmt_edge_args(else_args)
                    ));
                }
                MirTerminator::Return(Some(v)) => out.push_str(&format!("    ret %{}\n", v.0)),
                MirTerminator::Return(None) => out.push_str("    ret void\n"),
                MirTerminator::Unreachable => out.push_str("    unreachable\n"),
            }
        }
        out.push('\n');
    }
    out
}

/// Extracts per-function Last-Use Move `NodeId` map for downstream backends.
pub fn collect_last_use_move_nodes(mir: &MirProgram) -> BTreeMap<String, BTreeSet<NodeId>> {
    mir.functions
        .iter()
        .map(|f| (f.name.clone(), f.last_use_move_nodes.clone()))
        .collect()
}

/// Configuration for unified pure-MIR dead-function reachability pruning
/// (`compute_reachable_mir_fns`), shared by Cranelift JIT, LLVM AOT, and Kova KIR.
#[derive(Default)]
pub struct MirReachabilityOptions<'a> {
    /// Entry-point root function names (`main`, `@test`, `@ffi.export`, `@codegen.used`,
    /// Wasm exports, `Drop` impls, C callbacks).
    pub roots: BTreeSet<String>,
    /// Optional `dyn` vtable symbol -> method function names map.
    pub vtable_by_sym: BTreeMap<&'a str, &'a [String]>,
    /// Known `dyn` interface names (preventing wildcard method expansion when receiver is a `dyn` box).
    pub dyn_interface_names: BTreeSet<String>,
    /// All known C callback function names (conservative fallback if `__mir_c_fn_ptr` target is non-const).
    pub all_c_callbacks: BTreeSet<String>,
    /// When `true`, keep root names in `reachable_fns` even if absent from `mir.functions`
    /// (needed by LLVM AOT for `async fn` roots lowered separately from SSA MIR).
    pub keep_non_mir_roots: bool,
    /// When `true`, `MethodCall` conservatively retains unmangled `method` and any
    /// `*__<method>` / `*.<method>` function even when receiver type is known (used by Kova
    /// where method symbols may resolve via `__m__<T>__<m>`, `<T>__<m>`, `<T>.<m>`, or `<m>`).
    pub conservative_method_suffix: bool,
}

/// Output of unified pure-MIR dead-function reachability BFS (`compute_reachable_mir_fns`).
#[derive(Debug, Default)]
pub struct MirReachability {
    pub reachable_fns: BTreeSet<String>,
    pub used_vtables: BTreeSet<String>,
    pub used_c_callbacks: BTreeSet<String>,
}

fn strip_reachability_generic_args(ty: &str) -> &str {
    ty.split('[').next().unwrap_or(ty).trim()
}

/// Sound pure-MIR BFS reachability pruning from `opts.roots`.
///
/// Follows direct `Call`, `MethodCall` (with fail-safe unknown-receiver wildcard retention),
/// `__make_closure`, `__box_dyn`, `__taut_async_alloc`, `__mir_c_fn_ptr` / `c_fn_ptr`, and
/// `__kova_fn_ptr` with zero AST traversal.
pub fn compute_reachable_mir_fns(
    mir: &MirProgram,
    opts: &MirReachabilityOptions<'_>,
) -> MirReachability {
    let fn_map: BTreeMap<&str, &MirFunction> = mir
        .functions
        .iter()
        .map(|mf| (mf.name.as_str(), mf))
        .collect();
    let mangled_method_fns: Vec<&str> = mir
        .functions
        .iter()
        .map(|mf| mf.name.as_str())
        .filter(|name| name.starts_with("__m__"))
        .collect();

    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut used_vtables: BTreeSet<String> = BTreeSet::new();
    let mut used_c_callbacks: BTreeSet<String> = BTreeSet::new();
    let mut expanded_wildcard_methods: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = VecDeque::new();

    let enqueue = |name: String, visited: &mut BTreeSet<String>, queue: &mut VecDeque<String>| {
        if visited.insert(name.clone()) {
            queue.push_back(name);
        }
    };

    for r in &opts.roots {
        if opts.keep_non_mir_roots || fn_map.contains_key(r.as_str()) {
            enqueue(r.clone(), &mut visited, &mut queue);
        }
    }

    while let Some(cur) = queue.pop_front() {
        let Some(&mfn) = fn_map.get(cur.as_str()) else {
            continue;
        };
        let param_ty_map: BTreeMap<&str, &str> = mfn
            .params
            .iter()
            .map(|(n, t)| (n.as_str(), t.as_str()))
            .collect();
        let mut const_texts: BTreeMap<MirVal, &str> = BTreeMap::new();
        let mut known_exact_type: BTreeMap<MirVal, &str> = BTreeMap::new();
        let mut known_builtin_or_dyn: BTreeSet<MirVal> = BTreeSet::new();
        for bb in &mfn.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::ConstText { dst, val } => {
                        const_texts.insert(*dst, val.as_str());
                        known_exact_type.insert(*dst, "Text");
                    }
                    MirInst::ConstInt { dst, .. }
                    | MirInst::ConstFloat { dst, .. }
                    | MirInst::ConstBool { dst, .. }
                    | MirInst::CastInt { dst, .. }
                    | MirInst::EnumTagEq { dst, .. } => {
                        known_builtin_or_dyn.insert(*dst);
                    }
                    MirInst::BinOp { dst, ty, .. } | MirInst::UnaryOp { dst, ty, .. } => {
                        if *ty == MirType::Text {
                            known_exact_type.insert(*dst, "Text");
                        } else if ty.is_int_like()
                            || matches!(ty, MirType::Bool | MirType::Float | MirType::Float32)
                        {
                            known_builtin_or_dyn.insert(*dst);
                        }
                    }
                    MirInst::AllocRecord { dst, record, .. } => {
                        known_exact_type.insert(*dst, record.as_str());
                    }
                    MirInst::AllocEnum { dst, enum_name, .. } => {
                        known_exact_type.insert(*dst, enum_name.as_str());
                    }
                    MirInst::AllocList { dst, .. } => {
                        known_builtin_or_dyn.insert(*dst);
                    }
                    MirInst::LoadLocal { dst, name, ty, .. } => {
                        if let Some(&pty) = param_ty_map.get(name.as_str()) {
                            let head = strip_reachability_generic_args(pty);
                            if head.starts_with("dyn ") || opts.dyn_interface_names.contains(head) {
                                known_builtin_or_dyn.insert(*dst);
                            } else if !head.is_empty() && head != "Any" {
                                known_exact_type.insert(*dst, head);
                            }
                        } else if *ty == MirType::Text {
                            known_exact_type.insert(*dst, "Text");
                        } else if ty.is_int_like()
                            || matches!(ty, MirType::Bool | MirType::Float | MirType::Float32)
                        {
                            known_builtin_or_dyn.insert(*dst);
                        }
                    }
                    MirInst::Call {
                        dst, callee, ty, ..
                    } => {
                        if callee == "__box_dyn" {
                            known_builtin_or_dyn.insert(*dst);
                        } else if *ty == MirType::Text {
                            known_exact_type.insert(*dst, "Text");
                        } else if ty.is_int_like()
                            || matches!(ty, MirType::Bool | MirType::Float | MirType::Float32)
                        {
                            known_builtin_or_dyn.insert(*dst);
                        }
                    }
                    MirInst::FieldLoad { dst, ty, .. }
                    | MirInst::EnumFieldLoad { dst, ty, .. }
                    | MirInst::TupleLoad { dst, ty, .. } => {
                        if *ty == MirType::Text {
                            known_exact_type.insert(*dst, "Text");
                        } else if ty.is_int_like()
                            || matches!(ty, MirType::Bool | MirType::Float | MirType::Float32)
                        {
                            known_builtin_or_dyn.insert(*dst);
                        }
                    }
                    _ => {}
                }
            }
        }
        for bb in &mfn.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::Call { callee, args, .. } => {
                        if fn_map.contains_key(callee.as_str()) {
                            enqueue(callee.clone(), &mut visited, &mut queue);
                        }
                        if callee == "__make_closure" {
                            if let Some(a0) = args.first()
                                && let Some(&csym) = const_texts.get(a0)
                            {
                                enqueue(csym.to_string(), &mut visited, &mut queue);
                            } else {
                                // Fail-safe conservative: retain all closure functions if symbol isn't constant.
                                for &name in fn_map.keys() {
                                    if name.contains("__closure_") || name.starts_with("__cl_") {
                                        enqueue(name.to_string(), &mut visited, &mut queue);
                                    }
                                }
                            }
                        } else if callee == "__kova_fn_ptr" {
                            if let Some(a0) = args.first()
                                && let Some(&target_fn) = const_texts.get(a0)
                                && fn_map.contains_key(target_fn)
                            {
                                enqueue(target_fn.to_string(), &mut visited, &mut queue);
                            }
                        } else if callee == "__box_dyn" {
                            if let Some(a1) = args.get(1)
                                && let Some(&vsym) = const_texts.get(a1)
                            {
                                used_vtables.insert(vsym.to_string());
                                if let Some(mnames) = opts.vtable_by_sym.get(vsym) {
                                    for m in *mnames {
                                        enqueue(m.clone(), &mut visited, &mut queue);
                                    }
                                }
                            } else {
                                // Fail-safe conservative: retain all vtables and their impl methods.
                                for (&vsym, mnames) in &opts.vtable_by_sym {
                                    used_vtables.insert(vsym.to_string());
                                    for m in *mnames {
                                        enqueue(m.clone(), &mut visited, &mut queue);
                                    }
                                }
                            }
                        } else if callee == "__taut_async_alloc" {
                            if let Some(a1) = args.get(1)
                                && let Some(&poll_sym) = const_texts.get(a1)
                            {
                                enqueue(poll_sym.to_string(), &mut visited, &mut queue);
                            } else {
                                for &name in fn_map.keys() {
                                    if name.ends_with("__poll") {
                                        enqueue(name.to_string(), &mut visited, &mut queue);
                                    }
                                }
                            }
                        } else if callee == "__mir_c_fn_ptr" || callee == "c_fn_ptr" {
                            if let Some(a0) = args.first()
                                && let Some(&cb_sym) = const_texts.get(a0)
                            {
                                used_c_callbacks.insert(cb_sym.to_string());
                                enqueue(cb_sym.to_string(), &mut visited, &mut queue);
                            } else {
                                for cb in &opts.all_c_callbacks {
                                    used_c_callbacks.insert(cb.clone());
                                    enqueue(cb.clone(), &mut visited, &mut queue);
                                }
                            }
                        }
                    }
                    MirInst::MethodCall {
                        receiver, method, ..
                    } => {
                        if opts.conservative_method_suffix {
                            if fn_map.contains_key(method.as_str()) {
                                enqueue(method.clone(), &mut visited, &mut queue);
                            }
                            if expanded_wildcard_methods.insert(method.clone()) {
                                let suffix = format!("__{}", method);
                                let dot_suffix = format!(".{}", method);
                                let ov_marker = format!("__{}__ov__", method);
                                for &fname in fn_map.keys() {
                                    if fname.ends_with(&suffix)
                                        || fname.ends_with(&dot_suffix)
                                        || fname.contains(&ov_marker)
                                    {
                                        enqueue(fname.to_string(), &mut visited, &mut queue);
                                    }
                                }
                            }
                            continue;
                        }
                        let resolved_ty = mfn
                            .val_type_names
                            .get(receiver)
                            .map(|s| strip_reachability_generic_args(s.as_str()))
                            .filter(|s| !s.is_empty() && *s != "Any")
                            .or_else(|| known_exact_type.get(receiver).copied());
                        if let Some(tn) = resolved_ty {
                            if !tn.starts_with("dyn ") && !opts.dyn_interface_names.contains(tn) {
                                let mangled = format!("__m__{}__{}", tn, method);
                                if fn_map.contains_key(mangled.as_str()) {
                                    enqueue(mangled, &mut visited, &mut queue);
                                }
                                let ov_prefix = format!("__m__{}__{}__ov__", tn, method);
                                for &cand in &mangled_method_fns {
                                    if cand.starts_with(&ov_prefix) {
                                        enqueue(cand.to_string(), &mut visited, &mut queue);
                                    }
                                }
                            }
                        } else if known_builtin_or_dyn.contains(receiver) {
                            // Receiver is positively known to be a primitive, List, or `dyn`
                            // interface box (vtable impls are already enqueued via `__box_dyn`).
                        } else if expanded_wildcard_methods.insert(method.clone()) {
                            // Receiver type is genuinely unknown in MIR: fail-safe conservative
                            // fallback retains ALL inherent impls with this method name (even
                            // names like `get`/`len` or names shared with `dyn` trait methods).
                            let suffix = format!("__{}", method);
                            let ov_marker = format!("__{}__ov__", method);
                            for &cand in &mangled_method_fns {
                                if cand.ends_with(&suffix) || cand.contains(&ov_marker) {
                                    enqueue(cand.to_string(), &mut visited, &mut queue);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    MirReachability {
        reachable_fns: visited,
        used_vtables,
        used_c_callbacks,
    }
}

/// Returns `true` iff `callee` is a pure read-only / scalar leaf builtin guaranteed NEVER to
/// trigger a Perceus Copy-on-Write clone or invoke user code.
fn is_pure_no_cow_leaf_builtin(callee: &str) -> bool {
    if crate::rc_analysis::is_consuming_first_arg_call(
        callee,
        crate::rc_analysis::CallRcAbi::LLVM_AOT,
    ) || callee.starts_with("buf_")
        || callee.starts_with("rc_stat")
    {
        return false;
    }
    if let Some(decl) = taut_syntax::builtins::lookup_builtin_decl(callee) {
        return decl.is_pure && !decl.allocates;
    }
    matches!(
        callee,
        "wrapping_add"
            | "wrapping_sub"
            | "wrapping_mul"
            | "wrapping_neg"
            | "saturating_add"
            | "saturating_sub"
            | "saturating_mul"
            | "rotl"
            | "rotr"
            | "__ptr_add"
            | "text_len"
            | "text_byte_at"
            | "str_len"
            | "str_eq"
            | "str_cmp"
            | "text_eq"
            | "text_cmp"
            | "list_len"
            | "span_len"
            | "span_get"
    )
}

/// Fail-closed static check: returns `true` if `f`'s body (or `inout` entry uniqueness guards)
/// can possibly trigger a runtime Copy-on-Write clone (`taut_cow_record_abi`), either directly
/// via container/record mutation (`StoreIndex`, `FieldStore`, FBIP reuse) or transitively via
/// any call that is not a proven pure read-only leaf builtin.
///
/// Exhaustively matches every `MirInst` variant (zero wildcards) so any future instruction
/// must be explicitly audited for CoW safety.
pub fn mir_fn_body_may_cow(f: &MirFunction) -> bool {
    if !f.inout_params.is_empty() {
        return true;
    }
    for bb in &f.blocks {
        for inst in &bb.insts {
            let may_cow = match inst {
                MirInst::ConstInt { .. }
                | MirInst::ConstFloat { .. }
                | MirInst::ConstBool { .. }
                | MirInst::ConstText { .. }
                | MirInst::ConstCStr { .. }
                | MirInst::ConstUnit { .. }
                | MirInst::LoadLocal { .. }
                | MirInst::StoreLocal { .. }
                | MirInst::UnaryOp { .. }
                | MirInst::CastInt { .. }
                | MirInst::LoadIndex { .. }
                | MirInst::FieldLoad { .. }
                | MirInst::EnumTagEq { .. }
                | MirInst::EnumFieldLoad { .. }
                | MirInst::TupleLoad { .. }
                | MirInst::AllocEnum { .. }
                | MirInst::AllocTuple { .. }
                | MirInst::AllocList { .. }
                | MirInst::RcMove { .. }
                | MirInst::DropLocal { .. }
                | MirInst::AddrOfLocal { .. }
                | MirInst::MemLoad { .. }
                | MirInst::MemStore { .. }
                | MirInst::Trap { .. } => false,
                MirInst::BinOp { op, .. } => op == "Concat",
                MirInst::AllocRecord { reuse_from, .. } => reuse_from.is_some(),
                MirInst::StoreIndex { .. }
                | MirInst::FieldStore { .. }
                | MirInst::Unsupported { .. } => true,
                MirInst::Call { callee, .. } => !is_pure_no_cow_leaf_builtin(callee),
                MirInst::MethodCall {
                    method,
                    inout_slot,
                    inout_field,
                    ..
                } => {
                    inout_slot.is_some()
                        || inout_field.is_some()
                        || !matches!(
                            method.as_str(),
                            "wrapping_add"
                                | "wrapping_sub"
                                | "wrapping_mul"
                                | "saturating_add"
                                | "saturating_sub"
                                | "saturating_mul"
                                | "rotl"
                                | "rotr"
                        )
                }
            };
            if may_cow {
                return true;
            }
        }
    }
    false
}

/// Returns `true` iff `@mem.no_cow` function `f` requires emitting runtime TLS guard calls
/// (`taut_no_cow_enter` / `taut_no_cow_exit`). Pure read-only leaf functions (e.g. `Bytes.get`,
/// `Bytes.len`, `BitVec.get`) statically elide the TLS enter/exit pair with zero soundness loss.
pub fn mir_fn_needs_runtime_no_cow_guard(f: &MirFunction) -> bool {
    f.is_no_cow && mir_fn_body_may_cow(f)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mir_if_block_args_short_circuit_and_early_return_verify_and_eval() {
        let src = r#"
pub fn choose(flag Bool) Int {
    if flag { 10 } else { 20 }
}

pub fn single_ret(flag Bool) Int {
    let v = if flag { return 100 } else { 25 }
    v + 1
}

pub fn both_ret(flag Bool) Int {
    if flag { return 10 } else { return 20 }
}

pub fn short_circuit_and(flag Bool) Int {
    var x = 1
    let ok = flag && { x = 7; true }
    if ok { x * 10 + 1 } else { x * 10 }
}

pub fn short_circuit_or_ret(flag Bool) Int {
    var x = 2
    let ok = flag || { x = 9; return 55; false }
    if ok { x } else { -1 }
}

pub fn let_early_ret() Int {
    let a = { return 5; 1 }
    a + 1
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let mir = lower_program_to_mir(&prog);
        verify_mir_program(&mir).expect("lowered MIR must pass static verifier");
        let txt = format_mir(&mir);
        assert!(txt.contains("if_merge"), "expected block-param merge in:\n{}", txt);

        assert_eq!(eval_mir_fn(&mir, "choose", &[MirValue::Bool(true)]).unwrap(), MirValue::Int(10));
        assert_eq!(eval_mir_fn(&mir, "choose", &[MirValue::Bool(false)]).unwrap(), MirValue::Int(20));
        assert_eq!(eval_mir_fn(&mir, "single_ret", &[MirValue::Bool(true)]).unwrap(), MirValue::Int(100));
        assert_eq!(eval_mir_fn(&mir, "single_ret", &[MirValue::Bool(false)]).unwrap(), MirValue::Int(26));
        assert_eq!(eval_mir_fn(&mir, "both_ret", &[MirValue::Bool(true)]).unwrap(), MirValue::Int(10));
        assert_eq!(eval_mir_fn(&mir, "both_ret", &[MirValue::Bool(false)]).unwrap(), MirValue::Int(20));
        assert_eq!(eval_mir_fn(&mir, "short_circuit_and", &[MirValue::Bool(false)]).unwrap(), MirValue::Int(10));
        assert_eq!(eval_mir_fn(&mir, "short_circuit_and", &[MirValue::Bool(true)]).unwrap(), MirValue::Int(71));
        assert_eq!(eval_mir_fn(&mir, "short_circuit_or_ret", &[MirValue::Bool(true)]).unwrap(), MirValue::Int(2));
        assert_eq!(eval_mir_fn(&mir, "short_circuit_or_ret", &[MirValue::Bool(false)]).unwrap(), MirValue::Int(55));
        assert_eq!(eval_mir_fn(&mir, "let_early_ret", &[]).unwrap(), MirValue::Int(5));
    }

    #[test]
    fn mir_verifier_rejects_block_param_type_mismatch_and_non_dominated_branch_use() {
        // 1. Edge passes Bool to Int block parameter -> must be rejected!
        let bad_type_fn = MirFunction {
            name: "bad_edge_ty".into(),
            params: vec![("flag".into(), "Bool".into())],
            param_types: vec![MirType::Bool],
            inout_params: Vec::new(),
            call_inout_writebacks: BTreeMap::new(),
            inout_move_out_loads: BTreeMap::new(),
            ret_ty: "Int".into(),
            ret_mir_ty: MirType::Int,
            is_arena: false,
            is_fip: false,
            is_no_heap_alloc: false,
            is_no_cow: false,
            is_checkfree: false,
            link_section: None,
            is_naked: false,
            is_used: false,
            blocks: vec![
                BasicBlock {
                    id: BlockId(0),
                    label: "entry".into(),
                    params: vec![],
                    insts: vec![MirInst::LoadLocal {
                        dst: MirVal(0),
                        name: "flag".into(),
                        ty: MirType::Bool,
                        is_last_use_move: false,
                        node_id: NodeId::DUMMY,
                    }],
                    term: MirTerminator::Branch {
                        cond: MirVal(0),
                        then_bb: BlockId(1),
                        then_args: vec![],
                        else_bb: BlockId(2),
                        else_args: vec![],
                    },
                },
                BasicBlock {
                    id: BlockId(1),
                    label: "then".into(),
                    params: vec![],
                    insts: vec![MirInst::ConstInt { dst: MirVal(1), val: 10 }],
                    term: MirTerminator::Jump { target: BlockId(3), args: vec![MirVal(1)] },
                },
                BasicBlock {
                    id: BlockId(2),
                    label: "else".into(),
                    params: vec![],
                    insts: vec![MirInst::ConstBool { dst: MirVal(2), val: false }],
                    term: MirTerminator::Jump { target: BlockId(3), args: vec![MirVal(2)] },
                },
                BasicBlock {
                    id: BlockId(3),
                    label: "merge".into(),
                    params: vec![BlockParam { val: MirVal(3), ty: MirType::Int }],
                    insts: vec![],
                    term: MirTerminator::Return(Some(MirVal(3))),
                },
            ],
            loops: Vec::new(),
            val_types: BTreeMap::new(),
            val_int_widths: BTreeMap::new(),
            val_lines: BTreeMap::new(),
            val_spans: BTreeMap::new(),
            inst_spans: BTreeMap::new(),
            term_spans: BTreeMap::new(),
            val_origins: BTreeMap::new(),
            proved_no_overflow_vals: BTreeSet::new(),
            text_cmp_vals: BTreeSet::new(),
            unit_enum_eq_vals: BTreeSet::new(),
            local_types: BTreeMap::new(),
            local_type_names: BTreeMap::new(),
            val_type_names: BTreeMap::new(),
            local_stack_arrays: BTreeMap::new(),
            val_stack_arrays: BTreeMap::new(),
            last_use_move_nodes: BTreeSet::new(),
            stack_promoted_locals: BTreeSet::new(),
            fbip_reuse_pairs: BTreeMap::new(),
            async_frame_vars: BTreeSet::new(),
            folded_constants: 0,
            dce_removed: 0,
        };
        let err1 = verify_mir_fn(&bad_type_fn).expect_err("expected type mismatch rejection");
        assert!(
            err1.iter().any(|e| e.message.contains("mismatches block param")),
            "unexpected error: {:?}",
            err1
        );

        // 2. Value %1 defined ONLY in `then` (bb1) is used directly in `merge` (bb3) -> must be rejected!
        let bad_dom_fn = MirFunction {
            name: "bad_dominance".into(),
            params: vec![("flag".into(), "Bool".into())],
            param_types: vec![MirType::Bool],
            inout_params: Vec::new(),
            call_inout_writebacks: BTreeMap::new(),
            inout_move_out_loads: BTreeMap::new(),
            ret_ty: "Int".into(),
            ret_mir_ty: MirType::Int,
            is_arena: false,
            is_fip: false,
            is_no_heap_alloc: false,
            is_no_cow: false,
            is_checkfree: false,
            link_section: None,
            is_naked: false,
            is_used: false,
            blocks: vec![
                BasicBlock {
                    id: BlockId(0),
                    label: "entry".into(),
                    params: vec![],
                    insts: vec![MirInst::LoadLocal {
                        dst: MirVal(0),
                        name: "flag".into(),
                        ty: MirType::Bool,
                        is_last_use_move: false,
                        node_id: NodeId::DUMMY,
                    }],
                    term: MirTerminator::Branch {
                        cond: MirVal(0),
                        then_bb: BlockId(1),
                        then_args: vec![],
                        else_bb: BlockId(2),
                        else_args: vec![],
                    },
                },
                BasicBlock {
                    id: BlockId(1),
                    label: "then".into(),
                    params: vec![],
                    insts: vec![MirInst::ConstInt { dst: MirVal(1), val: 10 }],
                    term: MirTerminator::Jump { target: BlockId(3), args: vec![] },
                },
                BasicBlock {
                    id: BlockId(2),
                    label: "else".into(),
                    params: vec![],
                    insts: vec![MirInst::ConstInt { dst: MirVal(2), val: 20 }],
                    term: MirTerminator::Jump { target: BlockId(3), args: vec![] },
                },
                BasicBlock {
                    id: BlockId(3),
                    label: "merge".into(),
                    params: vec![],
                    insts: vec![],
                    // Buggy: directly returns %1 from bb1 without passing through a block param!
                    term: MirTerminator::Return(Some(MirVal(1))),
                },
            ],
            loops: Vec::new(),
            val_types: BTreeMap::new(),
            val_int_widths: BTreeMap::new(),
            val_lines: BTreeMap::new(),
            val_spans: BTreeMap::new(),
            inst_spans: BTreeMap::new(),
            term_spans: BTreeMap::new(),
            val_origins: BTreeMap::new(),
            proved_no_overflow_vals: BTreeSet::new(),
            text_cmp_vals: BTreeSet::new(),
            unit_enum_eq_vals: BTreeSet::new(),
            local_types: BTreeMap::new(),
            local_type_names: BTreeMap::new(),
            val_type_names: BTreeMap::new(),
            local_stack_arrays: BTreeMap::new(),
            val_stack_arrays: BTreeMap::new(),
            last_use_move_nodes: BTreeSet::new(),
            stack_promoted_locals: BTreeSet::new(),
            fbip_reuse_pairs: BTreeMap::new(),
            async_frame_vars: BTreeSet::new(),
            folded_constants: 0,
            dce_removed: 0,
        };
        let err2 = verify_mir_fn(&bad_dom_fn).expect_err("expected dominance rejection");
        assert!(
            err2.iter().any(|e| e.message.contains("does not dominate")),
            "unexpected error: {:?}",
            err2
        );
    }

    #[test]
    fn mir_constant_folding_dce_and_fbip_drop_reuse() {
        let src = r#"
pub record Node {
    v Int
}

pub fn transform_node(n Node) Node {
    let k = 10 + 20 * 3
    let dead = 999 + 1
    let nv = n.v + k
    Node { v = nv }
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let mir = lower_program_to_ssa_mir(&prog, &MirProofHints::default());
        verify_mir_program(&mir).expect("optimized MIR must pass static verifier");
        let f = &mir.functions[0];
        assert!(f.folded_constants >= 2, "expected const folding of 20*3 and 10+60, got {}", f.folded_constants);
        assert!(f.dce_removed >= 1, "expected DCE to drop dead constants, got {}", f.dce_removed);
        assert!(!f.fbip_reuse_pairs.is_empty(), "expected FBIP drop-reuse pairing for Node");
        let txt = format_mir(&mir);
        assert!(txt.contains("reuse.rc($n)"), "expected reuse.rc($n) in MIR:\n{}", txt);
    }

    #[test]
    fn mir_unsupported_and_shadowed_match_arm_liveness_safety() {
        // Paired test covering BOTH:
        // 1. Lowered scalar `match`: `let y = b` MUST NOT be marked `move.local $b$0` because
        //    backward liveness sees `LoadLocal($b$0)` in arm `0 => b.v + y.v`!
        // 2. Non-scalar enum `match`: MUST emit `Unsupported` and clear ALL move/reuse hints.
        let src = r#"
pub record Box {
    v Int
}

pub enum Tag {
    A
    B
}

pub fn shadowed_rc_with_scalar_match(flag Int) Int {
    let b = Box { v = 10 }
    {
        let b = Box { v = 20 }
        let y = b
        match flag {
            0 => b.v + y.v
            _ => y.v
        }
    }
}

pub fn shadowed_rc_with_enum_match(t Tag) Int {
    let b = Box { v = 10 }
    {
        let b = Box { v = 20 }
        let y = b
        match t {
            A => b.v + y.v
            B => y.v
        }
    }
}

pub fn shadowed_rc_with_unsafe(flag Int) Int {
    let b = Box { v = 10 }
    {
        let b = Box { v = 20 }
        let y = b
        let z = unsafe { flag + 1 }
        b.v + y.v + z
    }
}

pub fn shadowed_rc_with_unlowered_await(flag Int) Int {
    let b = Box { v = 10 }
    {
        let b = Box { v = 20 }
        let y = b
        let z = flag.await
        b.v + y.v + z
    }
}

pub fn shadowed_without_match(a Int) Int {
    let x = a
    {
        let x = a + 1
        let y = x
        y
    }
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let mir = lower_program_to_ssa_mir(&prog, &MirProofHints::default());
        verify_mir_program(&mir).expect("lowered MIR must pass static IR verifier");
        let txt = format_mir(&mir);

        // 1. Lowered scalar match: no Unsupported, AND the `let y = b` load in bb0 is NOT a move!
        let f_sc = mir
            .functions
            .iter()
            .find(|f| f.name == "shadowed_rc_with_scalar_match")
            .unwrap();
        assert!(!has_unsupported_inst(f_sc));
        let bb0_moves_b0 = f_sc.blocks[0].insts.iter().any(|inst| {
            matches!(
                inst,
                MirInst::LoadLocal {
                    name,
                    is_last_use_move: true,
                    ..
                } if name == "b$0"
            )
        });
        assert!(
            !bb0_moves_b0,
            "let y = b MUST NOT move b$0 when arm 0 reads b.v:\n{}",
            txt
        );

        // 2. Exhaustive user enum match: lowered cleanly WITHOUT Unsupported, AND `let y = b` MUST NOT move `b$0`!
        let f_enum = mir
            .functions
            .iter()
            .find(|f| f.name == "shadowed_rc_with_enum_match")
            .unwrap();
        assert!(
            !has_unsupported_inst(f_enum),
            "exhaustive Tag enum match should lower without Unsupported:\n{}",
            txt
        );
        let enum_bb0_moves_b0 = f_enum.blocks[0].insts.iter().any(|inst| {
            matches!(
                inst,
                MirInst::LoadLocal {
                    name,
                    is_last_use_move: true,
                    ..
                } if name == "b$0"
            )
        });
        assert!(
            !enum_bb0_moves_b0,
            "let y = b MUST NOT move b$0 when enum arm A reads b.v:\n{}",
            txt
        );

        // 2b. D-37: `unsafe` block lowers cleanly without Unsupported; first load (`let y = b`)
        // MUST NOT move `b$0`, while final load (`b.v`) safely moves `b$0`!
        let f_uns = mir
            .functions
            .iter()
            .find(|f| f.name == "shadowed_rc_with_unsafe")
            .unwrap();
        assert!(!has_unsupported_inst(f_uns));
        let b0_loads: Vec<bool> = f_uns.blocks[0]
            .insts
            .iter()
            .filter_map(|inst| match inst {
                MirInst::LoadLocal {
                    name,
                    is_last_use_move,
                    ..
                } if name == "b$0" => Some(*is_last_use_move),
                _ => None,
            })
            .collect();
        assert_eq!(
            b0_loads,
            vec![false, true],
            "let y = b MUST NOT move b$0 across unsafe block; only final b.v may move:\n{}",
            txt
        );

        // 2c. Truly unlowered `await`: Unsupported + Fail-Closed empty move/reuse hints!
        let f_aw = mir
            .functions
            .iter()
            .find(|f| f.name == "shadowed_rc_with_unlowered_await")
            .unwrap();
        assert!(has_unsupported_inst(f_aw));
        assert!(
            f_aw.last_use_move_nodes.is_empty() && f_aw.fbip_reuse_pairs.is_empty(),
            "shadowed_rc_with_unlowered_await must NOT mark move/reuse when MIR contains Unsupported:\n{}",
            txt
        );

        // 3. Positive control: identical shadowed binding without match still moves `x$0`.
        let f_ok = mir
            .functions
            .iter()
            .find(|f| f.name == "shadowed_without_match")
            .unwrap();
        assert!(!has_unsupported_inst(f_ok));
        assert!(
            !f_ok.last_use_move_nodes.is_empty(),
            "shadowed_without_match should still get last-use move:\n{}",
            txt
        );
    }

    #[test]
    fn mir_lowers_defer_lifo_payload_enum_match_range_and_bool_casts_without_unsupported() {
        let src = r#"
pub enum Shape {
    Unit
    Circle(Int)
    Rect(Int, Int)
}

pub fn area(s Shape) Int {
    match s {
        Unit => 0
        Circle(r) => r * r * 3
        Rect(w, h) => w * h
    }
}

pub fn defer_lifo_and_early_return(early Bool) Int {
    var log = 0
    {
        defer { log = log * 10 + 1 }
        defer { log = log * 10 + 2 }
        if early {
            return log
        }
        log = 9
    }
    log
}

pub fn defer_loop_break() Int {
    var acc = 0
    var i = 0
    while i < 5 {
        defer { acc += 10 }
        if i == 2 {
            break
        }
        acc += 1
        i += 1
    }
    acc
}

pub fn casts_and_range() Int {
    let r = 3..9
    let b1 = (true.as(Int)) + (false.as(Int))
    let b2 = if (42.as(Bool)) && !(0.as(Bool)) { 10 } else { 0 }
    r.start + r.end + b1 + b2
}

pub fn main() Int {
    let a = area(Unit) + area(Circle(2)) + area(Rect(4, 5))
    let d_norm = defer_lifo_and_early_return(false)
    let d_brk = defer_loop_break()
    let cr = casts_and_range()
    a * 10000 + d_norm * 10 + d_brk + cr
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let mir = lower_program_to_ssa_mir(&prog, &MirProofHints::default());
        verify_mir_program(&mir).expect("MIR with defer, payload enum match, range, bool casts must verify");
        for f in &mir.functions {
            assert!(
                !has_unsupported_inst(f),
                "unexpected MirInst::Unsupported in {}:\n{}",
                f.name,
                format_mir(&mir)
            );
        }
        // a = 0 + 12 + 20 = 32
        // d_norm: log=9, then defer2 (92), then defer1 (921) => 921
        // d_brk: i=0 (+1, defer +10 => 11), i=1 (+1, defer +10 => 22), i=2 (break runs defer +10 => 32) => 32
        // cr: 3 + 9 + 1 + 10 = 23
        // total = 32*10000 + 921*10 + 32 + 23 = 329265
        let val = eval_mir_fn(&mir, "main", &[]).expect("MIR eval must succeed");
        assert_eq!(val, MirValue::Int(329265));
        // Also check early return returns value evaluated BEFORE defer runs (standard Go/Zig/Taut semantics: 0)
        let early_val = eval_mir_fn(&mir, "defer_lifo_and_early_return", &[MirValue::Bool(true)])
            .expect("MIR eval early return");
        assert_eq!(early_val, MirValue::Int(0));
    }

    #[test]
    fn last_use_move_nodes_disambiguate_identical_span_offsets() {
        // Two reads of `x` that share the exact same byte offset `span.start` (as occurs after
        // macro/comptime expansion or multi-file splicing) MUST be tracked by distinct `NodeId`s:
        // the first read (`x` in `let y = x`) is NOT a last-use move, while the second read
        // (`x` in tail `y + x`) IS a last-use move, and their `NodeId`s cannot collide!
        let src = r#"
pub fn two_reads_same_span(x Int) Int {
    let y = x
    y + x
}
"#;
        let mut prog = taut_syntax::parse(src).unwrap();
        // Force both `Ident("x")` nodes to have the exact same `span.start = 42` while keeping
        // distinct `NodeId`s assigned by `assign_node_ids`.
        if let Item::Fn(f) = &mut prog.items[0] {
            if let Stmt::Let { value, .. } = &mut f.body.stmts[0] {
                value.span.start = 42;
            }
            if let Some(tail) = &mut f.body.tail {
                if let ExprKind::Binary { right, .. } = &mut tail.kind {
                    right.span.start = 42;
                }
            }
        }
        let mut x_ids = Vec::new();
        if let Item::Fn(f) = &prog.items[0] {
            if let Stmt::Let { value, .. } = &f.body.stmts[0] {
                x_ids.push(value.id);
            }
            if let Some(tail) = &f.body.tail {
                if let ExprKind::Binary { right, .. } = &tail.kind {
                    x_ids.push(right.id);
                }
            }
        }
        assert_eq!(x_ids.len(), 2);
        assert_ne!(x_ids[0], x_ids[1]);
        assert!(x_ids[0].is_valid() && x_ids[1].is_valid());

        let mir = lower_program_to_ssa_mir(&prog, &MirProofHints::default());
        let mf = &mir.functions[0];
        assert!(
            !mf.last_use_move_nodes.contains(&x_ids[0]),
            "first read of `x` must NOT be marked last-use move even when sharing span.start with the last read"
        );
        assert!(
            mf.last_use_move_nodes.contains(&x_ids[1]),
            "last read of `x` MUST be marked last-use move by its unique NodeId"
        );
    }

    #[test]
    fn mir_milestone2_scalar_match_and_while_break_continue_eval() {
        let src = r#"
pub fn match_lit_or_guard(x Int) Int {
    match x {
        1 | 2 => 10
        n if n > 5 => n * 2
        n if n == 5 => { return 55 }
        n if { if n == 4 { return 44 }; false } => 888
        7 => 999
        _ => -1
    }
}

pub fn match_bool_exhaustive(b Bool) Int {
    match b {
        true => 11
        false => 22
    }
}

pub fn match_non_exhaustive(x Int) Int {
    match x {
        1 => 10
        2 => 20
    }
}

pub fn while_sum_continue_break(n Int) Int {
    var i = 0
    var acc = 0
    while i < n {
        i = i + 1
        if i == 3 { continue }
        if i == 7 { break }
        acc = acc + i
    }
    acc
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let mir = lower_program_to_mir(&prog);
        verify_mir_program(&mir).expect("Milestone 2 MIR must pass static verifier");

        // Scalar match with literals, `|`, `Ident` binding, guard fallthrough, guard early return
        assert_eq!(eval_mir_fn(&mir, "match_lit_or_guard", &[MirValue::Int(1)]).unwrap(), MirValue::Int(10));
        assert_eq!(eval_mir_fn(&mir, "match_lit_or_guard", &[MirValue::Int(2)]).unwrap(), MirValue::Int(10));
        assert_eq!(eval_mir_fn(&mir, "match_lit_or_guard", &[MirValue::Int(7)]).unwrap(), MirValue::Int(14));
        assert_eq!(eval_mir_fn(&mir, "match_lit_or_guard", &[MirValue::Int(5)]).unwrap(), MirValue::Int(55));
        assert_eq!(eval_mir_fn(&mir, "match_lit_or_guard", &[MirValue::Int(4)]).unwrap(), MirValue::Int(44));
        assert_eq!(eval_mir_fn(&mir, "match_lit_or_guard", &[MirValue::Int(3)]).unwrap(), MirValue::Int(-1));

        // Exhaustive Bool match has NO Unsupported instruction
        let f_bool = mir.functions.iter().find(|f| f.name == "match_bool_exhaustive").unwrap();
        assert!(!has_unsupported_inst(f_bool));
        assert_eq!(eval_mir_fn(&mir, "match_bool_exhaustive", &[MirValue::Bool(true)]).unwrap(), MirValue::Int(11));
        assert_eq!(eval_mir_fn(&mir, "match_bool_exhaustive", &[MirValue::Bool(false)]).unwrap(), MirValue::Int(22));

        // Non-exhaustive Int match lowers fallthrough to first-class `MirInst::Trap` (not `Unsupported`)
        // and traps on unmatched inputs.
        let f_ne = mir.functions.iter().find(|f| f.name == "match_non_exhaustive").unwrap();
        assert!(!has_unsupported_inst(f_ne));
        assert!(f_ne.blocks.iter().any(|bb| bb.insts.iter().any(|i| matches!(
            i,
            MirInst::Trap { reason } if reason == "non-exhaustive match fallthrough"
        ))));
        assert_eq!(eval_mir_fn(&mir, "match_non_exhaustive", &[MirValue::Int(1)]).unwrap(), MirValue::Int(10));
        assert!(eval_mir_fn(&mir, "match_non_exhaustive", &[MirValue::Int(9)]).is_err());

        // While with continue & break: i=1,2,(skip 3),4,5,6,(break 7) => 1+2+4+5+6 = 18
        let f_wh = mir.functions.iter().find(|f| f.name == "while_sum_continue_break").unwrap();
        assert_eq!(f_wh.loops.len(), 1);
        assert!(f_wh.loops[0].has_break);
        assert!(f_wh.loops[0].has_continue);
        assert!(!f_wh.loops[0].has_nested_loop);
        assert!(!f_wh.loops[0].cond_has_side_effect_or_exit);
        assert_eq!(eval_mir_fn(&mir, "while_sum_continue_break", &[MirValue::Int(10)]).unwrap(), MirValue::Int(18));
        assert_eq!(eval_mir_fn(&mir, "while_sum_continue_break", &[MirValue::Int(4)]).unwrap(), MirValue::Int(7));
        assert_eq!(eval_mir_fn(&mir, "while_sum_continue_break", &[MirValue::Int(0)]).unwrap(), MirValue::Int(0));
    }

    #[test]
    fn mir_milestone3_casts_records_field_store_and_value_semantics_eval() {
        let src = r#"
pub record Point {
    x Int
    y Int
}

pub fn cast_wrap_cases(v Int) Int {
    let u8v = (wrapping { v.as(UInt8) }).as(Int)
    let i8v = (wrapping { v.as(Int8) }).as(Int)
    let i16v = (wrapping { v.as(Int16) }).as(Int)
    u8v * 100000 + i8v * 1000 + i16v
}

pub fn narrow_u8_add(a Int, b Int) Int {
    let x = a.as(UInt8)
    let y = b.as(UInt8)
    (x + y).as(Int)
}

pub fn narrow_u8_wrap_add(a Int, b Int) Int {
    let x = a.as(UInt8)
    let y = b.as(UInt8)
    (wrapping { wrapping_add(x, y).as(UInt8) }).as(Int)
}

pub fn record_value_semantics(x Int) Int {
    let a = Point { x = x, y = 20 }
    var b = a
    b.x = x + 100
    b.y += 5
    // `a` must be completely unaffected by mutating `b`!
    a.x * 1000 + b.x * 10 + (b.y - a.y)
}

pub fn record_branch_merge(flag Bool) Int {
    let p = if flag { Point { x = 3, y = 4 } } else { Point { x = 7, y = 8 } }
    p.x * 10 + p.y
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let mir = lower_program_to_mir(&prog);
        verify_mir_program(&mir).expect("Milestone 3 MIR must pass static verifier");
        for f in &mir.functions {
            assert!(!has_unsupported_inst(f), "unexpected Unsupported in {}", f.name);
        }

        // v = 256 -> u8=0, i8=0, i16=256 => 256
        assert_eq!(eval_mir_fn(&mir, "cast_wrap_cases", &[MirValue::Int(256)]).unwrap(), MirValue::Int(256));
        // v = -1 -> u8=255, i8=-1, i16=-1 => 25500000 - 1000 - 1 = 25498999
        assert_eq!(eval_mir_fn(&mir, "cast_wrap_cases", &[MirValue::Int(-1)]).unwrap(), MirValue::Int(25_498_999));
        // v = 128 -> u8=128, i8=-128, i16=128 => 12800000 - 128000 + 128 = 12672128
        assert_eq!(eval_mir_fn(&mir, "cast_wrap_cases", &[MirValue::Int(128)]).unwrap(), MirValue::Int(12_672_128));

        // D-08 checked UInt8 addition: in-range succeeds, overflow traps; explicit wrapping_add wraps mod 256.
        assert_eq!(
            eval_mir_fn(&mir, "narrow_u8_add", &[MirValue::Int(100), MirValue::Int(50)]).unwrap(),
            MirValue::Int(150)
        );
        assert!(
            eval_mir_fn(&mir, "narrow_u8_add", &[MirValue::Int(200), MirValue::Int(100)]).is_err(),
            "D-08: UInt8 addition 200 + 100 must trap on overflow"
        );
        assert_eq!(
            eval_mir_fn(&mir, "narrow_u8_wrap_add", &[MirValue::Int(200), MirValue::Int(100)]).unwrap(),
            MirValue::Int(44)
        );

        // record value semantics: a.x=2, b.x=102, b.y-a.y=5 => 2000 + 1020 + 5 = 3025
        assert_eq!(
            eval_mir_fn(&mir, "record_value_semantics", &[MirValue::Int(2)]).unwrap(),
            MirValue::Int(3025)
        );

        // record branch merge
        assert_eq!(eval_mir_fn(&mir, "record_branch_merge", &[MirValue::Bool(true)]).unwrap(), MirValue::Int(34));
        assert_eq!(eval_mir_fn(&mir, "record_branch_merge", &[MirValue::Bool(false)]).unwrap(), MirValue::Int(78));

        // Constant folding folds CastInt on constants cleanly too
        let opt_mir = lower_program_to_ssa_mir(&prog, &MirProofHints::default());
        verify_mir_program(&opt_mir).expect("optimized Milestone 3 MIR must pass static verifier");
    }

    #[test]
    fn d37_typed_memory_pointer_mir_lowering_verify_and_eval() {
        let src = r#"
pub fn write_i32_via_ptr(p MutPtr[Int32], v Int32) Unit {
    unsafe { ptr_write(p, v) }
}

pub fn ptr_roundtrip() Int {
    var a Int8 = 10.as(Int8)
    let pa = mut_ptr_of(a)
    unsafe { ptr_write(pa, (-5).as(Int8)) }

    var b UInt16 = 100.as(UInt16)
    let pb = mut_ptr_of(b)
    unsafe { volatile_write(pb, 60000.as(UInt16)) }
    let bv = unsafe { volatile_read(pb) }.as(Int)

    var c Int32 = 1.as(Int32)
    write_i32_via_ptr(mut_ptr_of(c), (-12345).as(Int32))

    var d Int64 = 0x11223344
    let pd = mut_ptr_of(d).as(MutPtr[UInt8])
    unsafe { ptr_write(pd, 0xFF.as(UInt8)) }
    let p1 = __ptr_add(pd, 1, 1)
    let byte1 = unsafe { ptr_read(p1) }.as(Int)

    var fl Bool = false
    let pfl = mut_ptr_of(fl)
    unsafe { ptr_write(pfl, true) }
    let fl_n = if fl { 1 } else { 0 }

    let null_p = 0.as(Ptr[Int64])
    let null_n = if ptr_is_null(null_p) { 1 } else { 0 }

    (a.as(Int)) + bv + (c.as(Int)) + (d.as(Int)) + byte1 + fl_n + null_n
}

pub fn oob_ptr_deref() Int {
    var x Int64 = 7
    let p = __ptr_add(ptr_of(x), 2, 8)
    unsafe { ptr_read(p) }
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let mir = lower_program_to_ssa_mir(&prog, &MirProofHints::default());
        verify_mir_program(&mir).expect("D-37 pointer MIR must pass static verifier");
        let txt = format_mir(&mir);

        let f_rt = mir.functions.iter().find(|f| f.name == "ptr_roundtrip").unwrap();
        assert!(
            !has_unsupported_inst(f_rt),
            "D-37 pointer function must have zero MirInst::Unsupported:\n{}",
            txt
        );
        assert!(
            has_unsafe_mem_inst(f_rt),
            "D-37 pointer function must emit canonical AddrOfLocal/MemLoad/MemStore:\n{}",
            txt
        );
        assert!(
            f_rt.last_use_move_nodes.is_empty() && f_rt.fbip_reuse_pairs.is_empty(),
            "functions with raw pointer MIR ops must fail-closed on move/reuse hints"
        );

        let expected: i64 = -5 + 60000 + (-12345) + 0x112233FF + 0x33 + 1 + 1;
        let res = eval_mir_fn(&mir, "ptr_roundtrip", &[]).expect("MIR eval ptr_roundtrip");
        assert_eq!(res, MirValue::Int(expected), "MIR:\n{}", txt);

        let oob = eval_mir_fn(&mir, "oob_ptr_deref", &[]);
        assert!(
            oob.is_err(),
            "out-of-bounds redzone pointer read must be caught cleanly by MIR eval, got {:?}",
            oob
        );
    }

    #[test]
    fn wave5_nested_inout_projection_move_out_loads_and_no_cow_mir_eval() {
        let src = r#"
import std.mem

pub record Mem {
    data Bytes
}

pub record Inst {
    memories List[Mem]
}

pub record Pair {
    left  Int
    right Int
}

pub record VecPair {
    left  List[Int]
    right List[Int]
}

pub fn swap_int(inout a Int, inout b Int) {
    let t = a
    a = b
    b = t
}

pub fn swap_list(inout a List[Int], inout b List[Int]) {
    let t = a
    a = b
    b = t
}

pub fn bump_byte0(inout b Bytes) {
    b.write_u32_le(0, 0x01020304)
}

impl Pair {
    pub fn add_into(self, inout dst Int) {
        dst = dst + self.left + self.right
    }
}

@mem.no_cow
pub fn write_nested_mem() Int {
    var b = Bytes.filled(16, 0)
    var inst = Inst { memories = [Mem { data = b }] }
    inst.memories[0].data.write_u32_le(0, 0x11223344)
    let first = inst.memories[0].data.read_u32_le(0)
    bump_byte0(inst.memories[0].data)
    let second = inst.memories[0].data.read_u32_le(0)
    first + second
}

pub fn swap_shared_and_extra_inout() Int {
    var vp = VecPair { left = [10, 20], right = [30] }
    let copy = vp
    swap_list(vp.left, vp.right)

    var p = Pair { left = 3, right = 4 }
    swap_int(p.left, p.right)

    var acc = 100
    p.add_into(acc)

    // vp.left == [30], vp.right == [10, 20], copy untouched ([10, 20], [30])
    // p.left == 4, p.right == 3, acc == 107
    vp.left[0] * 10000 + copy.left[0] * 1000 + p.left * 100 + p.right * 10 + acc
}

pub fn freeze_roundtrip() Int {
    let p = Pair { left = 41, right = 1 }
    let fp = rc_freeze_immortal(p)
    let ok = if rc_is_immortal(fp) { 1 } else { 0 }
    fp.left + fp.right + ok
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let mir = lower_program_to_ssa_mir(&prog, &MirProofHints::default());
        verify_mir_program(&mir).expect("Wave 5 MIR must pass static verifier");
        let txt = format_mir(&mir);

        let f_mem = mir
            .functions
            .iter()
            .find(|f| f.name == "write_nested_mem")
            .unwrap();
        assert!(
            !has_unsupported_inst(f_mem),
            "write_nested_mem must have zero MirInst::Unsupported:\n{}",
            txt
        );
        assert!(
            f_mem.is_no_cow,
            "write_nested_mem must propagate @mem.no_cow -> MirFunction.is_no_cow"
        );
        assert!(
            txt.contains("@mem.no_cow"),
            "format_mir must surface @mem.no_cow tag:\n{}",
            txt
        );
        // Both `inst.memories[0].data.write_u32_le(...)` and `bump_byte0(inst.memories[0].data)`
        // must annotate their leaf `FieldLoad` with 2 ancestors (`[inst, memories]`).
        let two_anc_count = f_mem
            .inout_move_out_loads
            .values()
            .filter(|ancs| ancs.len() == 2)
            .count();
        assert!(
            two_anc_count >= 2,
            "expected >= 2 leaf inout_move_out_loads entries with 2 ancestors ([inst, memories]), got {:?}\nMIR:\n{}",
            f_mem.inout_move_out_loads,
            txt
        );

        let res_mem = eval_mir_fn(&mir, "write_nested_mem", &[]).expect("eval write_nested_mem");
        assert_eq!(res_mem, MirValue::Int(0x11223344 + 0x01020304));

        let res_swap = eval_mir_fn(&mir, "swap_shared_and_extra_inout", &[])
            .expect("eval swap_shared_and_extra_inout");
        assert_eq!(res_swap, MirValue::Int(30 * 10000 + 10 * 1000 + 4 * 100 + 3 * 10 + 107));

        let res_freeze = eval_mir_fn(&mir, "freeze_roundtrip", &[]).expect("eval freeze_roundtrip");
        assert_eq!(res_freeze, MirValue::Int(43));
    }

    #[test]
    fn wave6a_bitfield_quantifier_and_all_7_simd_kinds_mir_lower_and_eval() {
        let src = r#"
pub record CtrlFlags {
    mode    UInt8 : 4
    level   UInt8 : 3
    enabled Bool  : 1
}

pub pure fn bitfield_roundtrip(m Int) Int {
    var f = CtrlFlags { mode = m.as(UInt8), level = 5.as(UInt8), enabled = true }
    let a = if f.enabled { (f.mode.as(Int)) * 10 + (f.level.as(Int)) } else { 0 }
    f.mode = 9.as(UInt8)
    f.enabled = false
    let b = if f.enabled { 1000 } else { f.mode.as(Int) }
    a * 100 + b
}

pub pure fn quant_eval_test() Int {
    let xs = [2, 4, 6, 8]
    let all_pos = forall i in 0..len(xs): xs[i] > 0
    let all_gt5 = forall i in 0..len(xs): xs[i] > 5
    let has_six = exists i in 0..len(xs): xs[i] == 6
    let has_nine = exists i in 0..len(xs): xs[i] == 9
    (if all_pos { 1000 } else { 0 })
        + (if !all_gt5 { 100 } else { 0 })
        + (if has_six { 10 } else { 0 })
        + (if !has_nine { 1 } else { 0 })
}

pub fn simd_all_7(
    a16 Float16x8,
    a32 Float32x4, b32 Float32x4,
    a32x8 Float32x8, b32x8 Float32x8,
    a64 Float64x4, b64 Float64x4,
    ai32 Int32x4, bi32 Int32x4,
    ai64 Int64x4, bi64 Int64x4,
    au8 UInt8x16, bu8 UInt8x16,
) Float32x4 {
    let _v16 = a16
    let v32 = a32 + b32
    let _v32x8 = a32x8 + b32x8
    let _v64 = a64 + b64
    let _vi32 = ai32 + bi32
    let _vi64 = ai64 + bi64
    let _vu8 = au8 + bu8
    v32
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let mir = lower_program_to_ssa_mir(&prog, &MirProofHints::default());
        verify_mir_program(&mir).expect("Wave 6A MIR must pass static verifier");
        let txt = format_mir(&mir);
        for fname in ["bitfield_roundtrip", "quant_eval_test", "simd_all_7"] {
            let f = mir.functions.iter().find(|f| f.name == fname).unwrap();
            assert!(
                !has_unsupported_inst(f),
                "{} must lower cleanly with zero MirInst::Unsupported:\n{}",
                fname,
                txt
            );
        }
        let bf_res = eval_mir_fn(&mir, "bitfield_roundtrip", &[MirValue::Int(3)])
            .expect("eval bitfield_roundtrip");
        assert_eq!(bf_res, MirValue::Int(35 * 100 + 9));

        let q_res = eval_mir_fn(&mir, "quant_eval_test", &[]).expect("eval quant_eval_test");
        assert_eq!(q_res, MirValue::Int(1111));
    }

    #[test]
    fn def80_unsigned_and_narrow_const_fold_preserves_msb_and_traps() {
        let src = r#"
pub fn u64_msb_sub() UInt64 {
    let hi UInt64 = (1.as(UInt64)) << (63.as(UInt64))
    hi - (1.as(UInt64))
}
pub fn u64_msb_add() UInt64 {
    let lo UInt64 = 9223372036854775807.as(UInt64)
    lo + (1.as(UInt64))
}
pub fn u8_overflow_trap() UInt8 {
    let a UInt8 = 255.as(UInt8)
    a + (1.as(UInt8))
}
pub fn u64_underflow_trap() UInt64 {
    let z UInt64 = 0.as(UInt64)
    z - (1.as(UInt64))
}
"#;
        let prog = taut_syntax::parse(src).unwrap();
        let mir = lower_program_to_ssa_mir(&prog, &MirProofHints::default());
        verify_mir_program(&mir).expect("DEF-80 MIR must pass static verifier");

        assert_eq!(
            eval_mir_fn(&mir, "u64_msb_sub", &[]).expect("u64_msb_sub must not trap"),
            MirValue::Int(i64::MAX)
        );
        assert_eq!(
            eval_mir_fn(&mir, "u64_msb_add", &[]).expect("u64_msb_add must not trap"),
            MirValue::Int(i64::MIN)
        );
        assert!(
            eval_mir_fn(&mir, "u8_overflow_trap", &[]).is_err(),
            "255u8 + 1u8 must NOT be folded away and MUST trap in MIR eval"
        );
        assert!(
            eval_mir_fn(&mir, "u64_underflow_trap", &[]).is_err(),
            "0u64 - 1u64 must NOT be folded away and MUST trap in MIR eval"
        );
    }

    #[test]
    fn mir_reachability_unknown_receiver_and_kova_fn_ptr() {
        let src = r#"
pub fn main(x Int) Int { x }
pub fn __m__MyMap__get(x Int) Int { x }
pub fn __m__MyBox__score(x Int) Int { x }
pub fn __m__DeadVec__len(x Int) Int { x }
pub fn kova_cb(x Int) Int { x }
"#;
        let parsed = taut_syntax::parse(src).expect("parse stub");
        let mut prog = lower_program_to_ssa_mir(&parsed, &Default::default());
        let main_fn = prog
            .functions
            .iter_mut()
            .find(|f| f.name == "main")
            .expect("main fn");
        main_fn.params = vec![("x".into(), "Any".into())];
        main_fn.param_types = vec![MirType::Any];
        main_fn.val_type_names.clear();
        let v_unk = MirVal(100);
        let v_txt = MirVal(101);
        let v_cb_name = MirVal(105);
        main_fn.blocks[0].insts = vec![
            MirInst::LoadLocal {
                dst: v_unk,
                name: "x".into(),
                ty: MirType::Any,
                is_last_use_move: false,
                node_id: taut_syntax::NodeId::DUMMY,
            },
            MirInst::MethodCall {
                dst: MirVal(102),
                receiver: v_unk,
                method: "get".into(),
                args: Vec::new(),
                ty: MirType::Int,
                inout_slot: None,
                inout_field: None,
            },
            MirInst::MethodCall {
                dst: MirVal(103),
                receiver: v_unk,
                method: "score".into(),
                args: Vec::new(),
                ty: MirType::Int,
                inout_slot: None,
                inout_field: None,
            },
            MirInst::ConstText {
                dst: v_txt,
                val: "hi".into(),
            },
            MirInst::MethodCall {
                dst: MirVal(104),
                receiver: v_txt,
                method: "len".into(),
                args: Vec::new(),
                ty: MirType::Int,
                inout_slot: None,
                inout_field: None,
            },
            MirInst::ConstText {
                dst: v_cb_name,
                val: "kova_cb".into(),
            },
            MirInst::Call {
                dst: MirVal(106),
                callee: "__kova_fn_ptr".into(),
                args: vec![v_cb_name],
                ty: MirType::Int,
            },
        ];

        let opts = MirReachabilityOptions {
            roots: ["main".to_string(), "async_export_root".to_string()]
                .into_iter()
                .collect(),
            dyn_interface_names: ["Scorer".to_string()].into_iter().collect(),
            keep_non_mir_roots: true,
            ..Default::default()
        };
        let reach = compute_reachable_mir_fns(&prog, &opts);
        assert!(reach.reachable_fns.contains("__m__MyMap__get"));
        assert!(reach.reachable_fns.contains("__m__MyBox__score"));
        assert!(!reach.reachable_fns.contains("__m__DeadVec__len"));
        assert!(reach.reachable_fns.contains("kova_cb"));
        assert!(reach.reachable_fns.contains("async_export_root"));
    }
}
