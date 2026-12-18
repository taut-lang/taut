//! Unified Declarative Builtin Registry (`taut-syntax`).
//!
//! Single source of truth for `BuiltinId`, signature/arity, purity/allocation/unsafe effects,
//! surface tier (`Core`, `GpuKernel`, `StdIntrinsic`), and explicit backend target support
//! (`HOST_JIT`, `LLVM_AOT`, `WASM32`, `MIR_EVAL`, `GPU`).
//!
//! Architectural boundary: this module intentionally contains **ZERO** C ABI symbol names,
//! **ZERO** GPU shader templates, and **ZERO** interpreter execution logic so adding or editing
//! a backend implementation never forces a rebuild of the root AST crate.

/// Stable dense identifier for every built-in function declared by the Taut language/runtime.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BuiltinId(pub u16);

/// Builtin surface tiers:
/// - `Core`: minimal universal language primitives (~10 total; zero math helpers like `min`/`max`/`round`!).
/// - `GpuKernel`: `@gpu.kernel` shader intrinsics (`gpu_*`).
/// - `StdIntrinsic`: low-level runtime/OS/bytes/SIMD/concurrency primitives backing `std.*`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuiltinTier {
    Core,
    GpuKernel,
    StdIntrinsic,
}

/// Bitmask of execution/codegen backends that implement a builtin.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TargetSupport(pub u8);

impl TargetSupport {
    pub const NONE: Self = Self(0);
    pub const HOST_JIT: Self = Self(1 << 0);
    pub const LLVM_AOT: Self = Self(1 << 1);
    pub const WASM32: Self = Self(1 << 2);
    pub const MIR_EVAL: Self = Self(1 << 3);
    pub const GPU: Self = Self(1 << 4);

    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub const fn contains(self, flag: Self) -> bool {
        (self.0 & flag.0) == flag.0
    }
}

/// Declarative signature, effect, and target-support metadata for a single builtin.
pub struct BuiltinDecl {
    pub id: BuiltinId,
    pub name: &'static str,
    pub tier: BuiltinTier,
    pub arity: usize,
    pub is_pure: bool,
    pub allocates: bool,
    pub is_unsafe: bool,
    pub param_types: &'static [&'static str],
    pub ret_type: &'static str,
    pub targets: TargetSupport,
}

/// Returns the strictly minimal Core language builtins available without imports.
/// Math/utility helpers (`min`, `max`, `round`, `floor`, `ceil`, `abs`, `clamp`, `sqrt`, `sum`)
/// live in `std.math` rather than the compiler builtin table.
pub fn core_builtin_names() -> &'static [&'static str] {
    &[
        "print",
        "len",
        "push",
        "panic",
        "Ok",
        "Err",
        "Some",
        "size_of",
        "align_of",
        "offset_of",
    ]
}

pub fn lookup_builtin_decl(name: &str) -> Option<&'static BuiltinDecl> {
    BUILTIN_DECLS.iter().find(|b| b.name == name)
}

pub fn builtin_decl_by_id(id: BuiltinId) -> Option<&'static BuiltinDecl> {
    BUILTIN_DECLS.get(id.0 as usize)
}

pub fn builtin_tier(name: &str) -> Option<BuiltinTier> {
    lookup_builtin_decl(name).map(|b| b.tier)
}

pub fn is_unsafe_builtin(name: &str) -> bool {
    lookup_builtin_decl(name).is_some_and(|b| b.is_unsafe)
}

pub fn is_mir_supported_builtin(name: &str) -> bool {
    lookup_builtin_decl(name).is_some_and(|b| b.targets.contains(TargetSupport::MIR_EVAL))
}

const C: BuiltinTier = BuiltinTier::Core;
const G: BuiltinTier = BuiltinTier::GpuKernel;
const S: BuiltinTier = BuiltinTier::StdIntrinsic;

const TS_ALL: TargetSupport = TargetSupport::HOST_JIT
    .union(TargetSupport::LLVM_AOT)
    .union(TargetSupport::WASM32)
    .union(TargetSupport::MIR_EVAL);
const TS_JIT_AOT_WASM: TargetSupport = TargetSupport::HOST_JIT
    .union(TargetSupport::LLVM_AOT)
    .union(TargetSupport::WASM32);
const TS_JIT_AOT_MIR: TargetSupport = TargetSupport::HOST_JIT
    .union(TargetSupport::LLVM_AOT)
    .union(TargetSupport::MIR_EVAL);
const TS_JIT_AOT: TargetSupport = TargetSupport::HOST_JIT.union(TargetSupport::LLVM_AOT);

/// Compact declarative row builder: `flags` 3-bit mask `0b{pure}{allocates}{unsafe}`.
const fn b(
    id: u16,
    name: &'static str,
    tier: BuiltinTier,
    arity: usize,
    flags: u8,
    param_types: &'static [&'static str],
    ret_type: &'static str,
    targets: TargetSupport,
) -> BuiltinDecl {
    BuiltinDecl {
        id: BuiltinId(id),
        name,
        tier,
        arity,
        is_pure: (flags & 0b100) != 0,
        allocates: (flags & 0b010) != 0,
        is_unsafe: (flags & 0b001) != 0,
        param_types,
        ret_type,
        targets,
    }
}

pub const BUILTIN_DECLS: &[BuiltinDecl] = &[
    b(0, "print", C, 1, 0b000, &["Any"], "Unit", TS_ALL),
    b(1, "len", C, 1, 0b100, &["Any"], "Int", TS_ALL),
    b(2, "push", C, 2, 0b110, &["Any", "Any"], "List[Any]", TS_ALL),
    b(3, "list_filled", S, 2, 0b110, &["Int", "Any"], "List[Any]", TS_ALL),
    b(4, "list_pop_shrink", S, 1, 0b110, &["Any"], "List[Any]", TS_ALL),
    b(5, "list_clear", S, 1, 0b110, &["Any"], "List[Any]", TS_ALL),
    b(6, "list_extend", S, 2, 0b110, &["Any", "Any"], "List[Any]", TS_ALL),
    b(7, "list_slice", S, 3, 0b110, &["Any", "AnyInt", "AnyInt"], "List[Any]", TS_ALL),
    b(8, "yield_val", S, 1, 0b010, &["Any"], "Any", TS_JIT_AOT),
    b(9, "block_on", S, 1, 0b010, &["Any"], "Any", TS_JIT_AOT),
    b(10, "async_task", S, 1, 0b010, &["Any"], "Future[Any]", TS_JIT_AOT),
    b(11, "future_poll", S, 1, 0b000, &["Any"], "Bool", TS_JIT_AOT),
    b(12, "future_result", S, 1, 0b000, &["Any"], "Any", TS_JIT_AOT),
    b(13, "future_wait_hint", S, 1, 0b000, &["Any"], "Int", TS_JIT_AOT),
    b(14, "panic", C, 1, 0b100, &["Text"], "Any", TS_ALL),
    b(15, "Ok", C, 1, 0b110, &["Any"], "Result[Any, Any]", TS_ALL),
    b(16, "Err", C, 1, 0b110, &["Any"], "Result[Any, Any]", TS_ALL),
    b(17, "Some", C, 1, 0b110, &["Any"], "Option[Any]", TS_ALL),
    b(18, "byte_at", S, 2, 0b100, &["Text", "Int"], "Int", TS_ALL),
    b(19, "str_slice", S, 3, 0b110, &["Text", "Int", "Int"], "Text", TS_ALL),
    b(20, "byte_to_text", S, 1, 0b110, &["Int"], "Text", TS_ALL),
    b(21, "int_to_text", S, 1, 0b110, &["AnyInt"], "Text", TS_ALL),
    b(22, "int_fmt_radix", S, 4, 0b110, &["AnyInt", "AnyInt", "AnyInt", "AnyInt"], "Text", TS_ALL),
    b(23, "str_concat", S, 2, 0b110, &["Text", "Text"], "Text", TS_ALL),
    b(24, "int_to_float", S, 1, 0b100, &["Int"], "Float", TS_ALL),
    b(25, "float_to_int", S, 1, 0b100, &["Float"], "Int", TS_ALL),
    b(26, "float_to_text", S, 1, 0b110, &["Float"], "Text", TS_ALL),
    b(27, "float_fmt_fixed", S, 2, 0b110, &["Float", "AnyInt"], "Text", TS_ALL),
    b(28, "parse_float", S, 1, 0b100, &["Text"], "Float", TS_ALL),
    b(29, "float_is_nan", S, 1, 0b100, &["Float"], "Bool", TS_ALL),
    b(30, "is_finite", S, 1, 0b100, &["Float"], "Bool", TS_ALL),
    b(31, "float_bits", S, 1, 0b100, &["Float"], "Int", TS_ALL),
    b(32, "f32_from_bits", S, 1, 0b100, &["AnyInt"], "Float32", TS_ALL),
    b(33, "f32_to_bits", S, 1, 0b100, &["Float32"], "Int", TS_ALL),
    b(34, "f64_from_bits", S, 1, 0b100, &["AnyInt"], "Float", TS_ALL),
    b(35, "f64_to_bits", S, 1, 0b100, &["Float"], "Int", TS_ALL),
    b(36, "math_sqrt", S, 1, 0b100, &["Float"], "Float", TS_ALL),
    b(37, "math_exp", S, 1, 0b100, &["Float"], "Float", TS_ALL),
    b(38, "math_log", S, 1, 0b100, &["Float"], "Float", TS_ALL),
    b(39, "math_sin", S, 1, 0b100, &["Float"], "Float", TS_ALL),
    b(40, "math_cos", S, 1, 0b100, &["Float"], "Float", TS_ALL),
    b(41, "math_tanh", S, 1, 0b100, &["Float"], "Float", TS_ALL),
    b(42, "math_pow", S, 2, 0b100, &["Float", "Float"], "Float", TS_ALL),
    b(43, "math_fma", S, 3, 0b100, &["Float", "Float", "Float"], "Float", TS_ALL),
    b(44, "buf_new", S, 0, 0b110, &[], "Int", TS_ALL),
    b(45, "buf_push_str", S, 2, 0b110, &["Int", "Text"], "Int", TS_ALL),
    b(46, "buf_push_slice", S, 4, 0b100, &["Int", "Text", "AnyInt", "AnyInt"], "Int", TS_ALL),
    b(47, "buf_push_bytes_range", S, 4, 0b100, &["Int", "Bytes", "AnyInt", "AnyInt"], "Int", TS_ALL),
    b(48, "buf_push_byte", S, 2, 0b110, &["Int", "Int"], "Int", TS_ALL),
    b(49, "buf_finish", S, 1, 0b110, &["Int"], "Text", TS_ALL),
    b(50, "sys_write_stdout", S, 1, 0b000, &["Text"], "Int", TS_JIT_AOT_MIR),
    b(51, "sys_write_stderr", S, 1, 0b000, &["Text"], "Int", TS_JIT_AOT_MIR),
    b(52, "sys_read_line", S, 0, 0b010, &[], "Text", TS_JIT_AOT),
    b(53, "sys_is_eof", S, 0, 0b000, &[], "Bool", TS_JIT_AOT),
    b(54, "sys_env", S, 1, 0b010, &["Text"], "Text", TS_JIT_AOT),
    b(55, "sys_set_env", S, 2, 0b000, &["Text", "Text"], "Bool", TS_JIT_AOT),
    b(56, "sys_cwd", S, 0, 0b010, &[], "Text", TS_JIT_AOT),
    b(57, "sys_read_file", S, 1, 0b010, &["Text"], "Text", TS_JIT_AOT),
    b(58, "sys_file_ok", S, 0, 0b000, &[], "Bool", TS_JIT_AOT),
    b(59, "sys_write_file", S, 2, 0b000, &["Text", "Text"], "Bool", TS_JIT_AOT),
    b(60, "sys_exec", S, 1, 0b010, &["Text"], "Text", TS_JIT_AOT),
    b(61, "sys_exec_args", S, 2, 0b010, &["Text", "Any"], "Text", TS_JIT_AOT),
    b(62, "sys_exec_stderr", S, 0, 0b010, &[], "Text", TS_JIT_AOT),
    b(63, "sys_exec_exit_code", S, 0, 0b000, &[], "Int", TS_JIT_AOT),
    b(64, "sys_fs_open", S, 2, 0b000, &["Text", "Text"], "Int", TS_JIT_AOT),
    b(65, "sys_fs_read_bytes", S, 2, 0b010, &["AnyInt", "AnyInt"], "Bytes", TS_JIT_AOT),
    b(66, "sys_fs_write_bytes", S, 2, 0b000, &["AnyInt", "Any"], "Int", TS_JIT_AOT),
    b(67, "sys_fs_seek", S, 3, 0b000, &["AnyInt", "AnyInt", "AnyInt"], "Int", TS_JIT_AOT),
    b(68, "sys_fs_flush", S, 1, 0b000, &["AnyInt"], "Bool", TS_JIT_AOT),
    b(69, "sys_fs_close", S, 1, 0b000, &["AnyInt"], "Bool", TS_JIT_AOT),
    b(70, "sys_fs_read_file_bytes", S, 1, 0b010, &["Text"], "Bytes", TS_JIT_AOT),
    b(71, "sys_fs_write_file_bytes", S, 2, 0b000, &["Text", "Any"], "Bool", TS_JIT_AOT),
    b(72, "sys_fs_exists", S, 1, 0b000, &["Text"], "Bool", TS_JIT_AOT),
    b(73, "sys_fs_is_dir", S, 1, 0b000, &["Text"], "Bool", TS_JIT_AOT),
    b(74, "sys_fs_is_file", S, 1, 0b000, &["Text"], "Bool", TS_JIT_AOT),
    b(75, "sys_fs_file_size", S, 1, 0b000, &["Text"], "Int", TS_JIT_AOT),
    b(76, "sys_fs_mtime_ms", S, 1, 0b000, &["Text"], "Int", TS_JIT_AOT),
    b(77, "sys_fs_mkdir_all", S, 1, 0b000, &["Text"], "Bool", TS_JIT_AOT),
    b(78, "sys_fs_remove_file", S, 1, 0b000, &["Text"], "Bool", TS_JIT_AOT),
    b(79, "sys_fs_remove_dir_all", S, 1, 0b000, &["Text"], "Bool", TS_JIT_AOT),
    b(80, "sys_fs_rename", S, 2, 0b000, &["Text", "Text"], "Bool", TS_JIT_AOT),
    b(81, "sys_fs_read_dir", S, 1, 0b010, &["Text"], "List[Text]", TS_JIT_AOT),
    b(82, "sys_http_open", S, 4, 0b000, &["Text", "Text", "Text", "Text"], "Int", TS_JIT_AOT),
    b(83, "sys_http_sse_open", S, 3, 0b000, &["Text", "Text", "Text"], "Int", TS_JIT_AOT),
    b(84, "sys_http_sse_next_line", S, 1, 0b010, &["Int"], "Text", TS_JIT_AOT),
    b(85, "sys_http_sse_eof", S, 1, 0b000, &["Int"], "Bool", TS_JIT_AOT),
    b(86, "sys_http_sse_error", S, 1, 0b010, &["Int"], "Text", TS_JIT_AOT),
    b(87, "sys_http_sse_close", S, 1, 0b000, &["Int"], "Int", TS_JIT_AOT),
    b(88, "clz", S, 1, 0b100, &["AnyInt"], "Int", TS_ALL),
    b(89, "ctz", S, 1, 0b100, &["AnyInt"], "Int", TS_ALL),
    b(90, "popcnt", S, 1, 0b100, &["AnyInt"], "Int", TS_ALL),
    b(91, "bswap16", S, 1, 0b100, &["AnyInt"], "UInt16", TS_ALL),
    b(92, "bswap32", S, 1, 0b100, &["AnyInt"], "UInt32", TS_ALL),
    b(93, "bswap64", S, 1, 0b100, &["AnyInt"], "UInt64", TS_ALL),
    b(94, "rotl64", S, 2, 0b100, &["AnyInt", "AnyInt"], "UInt64", TS_ALL),
    b(95, "rotr64", S, 2, 0b100, &["AnyInt", "AnyInt"], "UInt64", TS_ALL),
    b(96, "wrapping_add", S, 2, 0b100, &["AnyInt", "AnyInt"], "Int", TS_ALL),
    b(97, "wrapping_sub", S, 2, 0b100, &["AnyInt", "AnyInt"], "Int", TS_ALL),
    b(98, "wrapping_mul", S, 2, 0b100, &["AnyInt", "AnyInt"], "Int", TS_ALL),
    b(99, "saturating_add", S, 2, 0b100, &["AnyInt", "AnyInt"], "Int", TS_ALL),
    b(100, "saturating_sub", S, 2, 0b100, &["AnyInt", "AnyInt"], "Int", TS_ALL),
    b(101, "f32_to_text", S, 1, 0b110, &["Float32"], "Text", TS_ALL),
    b(102, "parse_f32", S, 1, 0b100, &["Text"], "Float32", TS_ALL),
    b(103, "bytes_new", S, 1, 0b110, &["AnyInt"], "Bytes", TS_ALL),
    b(104, "bytes_filled", S, 2, 0b110, &["AnyInt", "AnyInt"], "Bytes", TS_ALL),
    b(105, "bytes_len", S, 1, 0b100, &["Bytes"], "Int", TS_ALL),
    b(106, "bytes_get", S, 2, 0b100, &["Bytes", "AnyInt"], "UInt8", TS_ALL),
    b(107, "bytes_set", S, 3, 0b110, &["Bytes", "AnyInt", "AnyInt"], "Bytes", TS_ALL),
    b(108, "bytes_push", S, 2, 0b110, &["Bytes", "AnyInt"], "Bytes", TS_ALL),
    b(109, "bytes_read_u16_le", S, 2, 0b100, &["Bytes", "AnyInt"], "UInt16", TS_ALL),
    b(110, "bytes_read_u16_be", S, 2, 0b100, &["Bytes", "AnyInt"], "UInt16", TS_ALL),
    b(111, "bytes_read_u32_le", S, 2, 0b100, &["Bytes", "AnyInt"], "UInt32", TS_ALL),
    b(112, "bytes_read_u32_be", S, 2, 0b100, &["Bytes", "AnyInt"], "UInt32", TS_ALL),
    b(113, "bytes_read_u64_le", S, 2, 0b100, &["Bytes", "AnyInt"], "UInt64", TS_ALL),
    b(114, "bytes_read_u64_be", S, 2, 0b100, &["Bytes", "AnyInt"], "UInt64", TS_ALL),
    b(115, "bytes_write_u16_le", S, 3, 0b110, &["Bytes", "AnyInt", "AnyInt"], "Bytes", TS_ALL),
    b(116, "bytes_write_u16_be", S, 3, 0b110, &["Bytes", "AnyInt", "AnyInt"], "Bytes", TS_ALL),
    b(117, "bytes_write_u32_le", S, 3, 0b110, &["Bytes", "AnyInt", "AnyInt"], "Bytes", TS_ALL),
    b(118, "bytes_write_u32_be", S, 3, 0b110, &["Bytes", "AnyInt", "AnyInt"], "Bytes", TS_ALL),
    b(119, "bytes_write_u64_le", S, 3, 0b110, &["Bytes", "AnyInt", "AnyInt"], "Bytes", TS_ALL),
    b(120, "bytes_write_u64_be", S, 3, 0b110, &["Bytes", "AnyInt", "AnyInt"], "Bytes", TS_ALL),
    b(121, "bytes_push_u16_le", S, 2, 0b110, &["Bytes", "AnyInt"], "Bytes", TS_ALL),
    b(122, "bytes_push_u16_be", S, 2, 0b110, &["Bytes", "AnyInt"], "Bytes", TS_ALL),
    b(123, "bytes_push_u32_le", S, 2, 0b110, &["Bytes", "AnyInt"], "Bytes", TS_ALL),
    b(124, "bytes_push_u32_be", S, 2, 0b110, &["Bytes", "AnyInt"], "Bytes", TS_ALL),
    b(125, "bytes_push_u64_le", S, 2, 0b110, &["Bytes", "AnyInt"], "Bytes", TS_ALL),
    b(126, "bytes_push_u64_be", S, 2, 0b110, &["Bytes", "AnyInt"], "Bytes", TS_ALL),
    b(127, "bytes_slice", S, 3, 0b110, &["Any", "AnyInt", "AnyInt"], "BytesSlice", TS_ALL),
    b(128, "slice_len", S, 1, 0b100, &["BytesSlice"], "Int", TS_ALL),
    b(129, "slice_get", S, 2, 0b100, &["BytesSlice", "AnyInt"], "UInt8", TS_ALL),
    b(130, "bytes_to_text", S, 1, 0b110, &["Bytes"], "Text", TS_ALL),
    b(131, "bytes_slice_to_text", S, 3, 0b110, &["Bytes", "AnyInt", "AnyInt"], "Text", TS_ALL),
    b(132, "bytes_eq_range", S, 5, 0b100, &["Bytes", "AnyInt", "Bytes", "AnyInt", "AnyInt"], "Bool", TS_ALL),
    b(133, "bytes_eq_text_range", S, 4, 0b100, &["Bytes", "AnyInt", "AnyInt", "Text"], "Bool", TS_ALL),
    b(134, "bytes_copy_range", S, 5, 0b110, &["Bytes", "AnyInt", "Bytes", "AnyInt", "AnyInt"], "Bytes", TS_ALL),
    b(135, "bytes_append", S, 2, 0b110, &["Bytes", "Bytes"], "Bytes", TS_ALL),
    b(136, "bytes_push_text", S, 2, 0b110, &["Bytes", "Text"], "Bytes", TS_ALL),
    b(137, "bytes_append_range", S, 4, 0b110, &["Bytes", "Bytes", "AnyInt", "AnyInt"], "Bytes", TS_ALL),
    b(138, "bytes_clear", S, 1, 0b110, &["Bytes"], "Bytes", TS_ALL),
    b(139, "text_to_bytes", S, 1, 0b110, &["Text"], "Bytes", TS_ALL),
    b(140, "bytes_ptr", S, 1, 0b100, &["Bytes"], "Ptr[UInt8]", TS_JIT_AOT_WASM),
    b(141, "list_data_ptr", S, 1, 0b100, &["Any"], "Ptr[UInt8]", TS_JIT_AOT_WASM),
    b(142, "gpu_global_id_x", G, 0, 0b100, &[], "Int", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(143, "gpu_global_id_y", G, 0, 0b100, &[], "Int", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(144, "gpu_global_id_z", G, 0, 0b100, &[], "Int", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(145, "gpu_local_id_x", G, 0, 0b100, &[], "Int", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(146, "gpu_local_id_y", G, 0, 0b100, &[], "Int", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(147, "gpu_local_id_z", G, 0, 0b100, &[], "Int", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(148, "gpu_group_id_x", G, 0, 0b100, &[], "Int", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(149, "gpu_group_id_y", G, 0, 0b100, &[], "Int", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(150, "gpu_group_id_z", G, 0, 0b100, &[], "Int", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(151, "gpu_lane_id", G, 0, 0b100, &[], "Int", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(152, "gpu_simdgroup_id", G, 0, 0b100, &[], "Int", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(153, "gpu_simd_sum", G, 1, 0b100, &["Float32"], "Float32", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(154, "gpu_simd_max", G, 1, 0b100, &["Float32"], "Float32", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(155, "gpu_u16_bits_to_f32", G, 1, 0b100, &["AnyInt"], "Float32", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(156, "gpu_u16_bits_to_f16", G, 1, 0b100, &["AnyInt"], "Float16", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(157, "gpu_u8_to_i8_f32", G, 1, 0b100, &["AnyInt"], "Float32", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(158, "gpu_fma", G, 3, 0b100, &["Float32", "Float32", "Float32"], "Float32", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::MIR_EVAL).union(TargetSupport::WASM32)),
    b(159, "gpu_mma_zero", G, 1, 0b000, &["AnyInt"], "Int", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(160, "gpu_mma_load_a", G, 5, 0b000, &["AnyInt", "Any", "AnyInt", "AnyInt", "AnyInt"], "Int", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(161, "gpu_mma_load_b", G, 5, 0b000, &["AnyInt", "Any", "AnyInt", "AnyInt", "AnyInt"], "Int", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(162, "gpu_mma_load_c", G, 4, 0b000, &["AnyInt", "Any", "AnyInt", "AnyInt"], "Int", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(163, "gpu_mma_mad", G, 3, 0b000, &["AnyInt", "AnyInt", "AnyInt"], "Int", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(164, "gpu_mma_store_sh", G, 4, 0b000, &["AnyInt", "Any", "AnyInt", "AnyInt"], "Int", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(165, "gpu_barrier", G, 0, 0b000, &[], "Int", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(166, "gpu_simd_barrier", G, 0, 0b000, &[], "Int", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(167, "gpu_shared_f32", G, 1, 0b100, &["AnyInt"], "List[Float32]", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(168, "gpu_shared_f16", G, 1, 0b100, &["AnyInt"], "List[Float16]", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(169, "gpu_shared_i32", G, 1, 0b100, &["AnyInt"], "List[Int32]", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(170, "gpu_shared_u32", G, 1, 0b100, &["AnyInt"], "List[UInt32]", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(171, "gpu_target_has_subgroups", G, 0, 0b100, &[], "Bool", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(172, "gpu_target_has_f16", G, 0, 0b100, &[], "Bool", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(173, "gpu_target_is_wgsl", G, 0, 0b100, &[], "Bool", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::WASM32)),
    b(174, "gpu_exp", G, 1, 0b100, &["Float32"], "Float32", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::MIR_EVAL).union(TargetSupport::WASM32)),
    b(175, "gpu_sqrt", G, 1, 0b100, &["Float32"], "Float32", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::MIR_EVAL).union(TargetSupport::WASM32)),
    b(176, "gpu_rsqrt", G, 1, 0b100, &["Float32"], "Float32", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::MIR_EVAL).union(TargetSupport::WASM32)),
    b(177, "gpu_cos", G, 1, 0b100, &["Float32"], "Float32", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::MIR_EVAL).union(TargetSupport::WASM32)),
    b(178, "gpu_sin", G, 1, 0b100, &["Float32"], "Float32", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::MIR_EVAL).union(TargetSupport::WASM32)),
    b(179, "gpu_pow", G, 2, 0b100, &["Float32", "Float32"], "Float32", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::MIR_EVAL).union(TargetSupport::WASM32)),
    b(180, "gpu_tanh", G, 1, 0b100, &["Float32"], "Float32", TargetSupport::LLVM_AOT.union(TargetSupport::HOST_JIT).union(TargetSupport::GPU).union(TargetSupport::MIR_EVAL).union(TargetSupport::WASM32)),
    b(181, "gpu_embedded_msl", G, 0, 0b100, &[], "Text", TargetSupport::HOST_JIT.union(TargetSupport::LLVM_AOT).union(TargetSupport::WASM32).union(TargetSupport::GPU)),
    b(182, "gpu_embedded_wgsl", G, 0, 0b100, &[], "Text", TargetSupport::HOST_JIT.union(TargetSupport::LLVM_AOT).union(TargetSupport::WASM32).union(TargetSupport::GPU)),
    b(183, "gpu_embedded_cuda", G, 0, 0b100, &[], "Text", TargetSupport::HOST_JIT.union(TargetSupport::LLVM_AOT).union(TargetSupport::WASM32).union(TargetSupport::GPU)),
    b(184, "gpu_embedded_stablehlo", G, 0, 0b100, &[], "Text", TargetSupport::HOST_JIT.union(TargetSupport::LLVM_AOT).union(TargetSupport::WASM32).union(TargetSupport::GPU)),
    b(185, "gpu_embedded_plan", G, 0, 0b100, &[], "Text", TargetSupport::HOST_JIT.union(TargetSupport::LLVM_AOT).union(TargetSupport::WASM32).union(TargetSupport::GPU)),
    b(186, "gpu_embedded_msl_opt", G, 1, 0b100, &["Text"], "Text", TargetSupport::HOST_JIT.union(TargetSupport::LLVM_AOT).union(TargetSupport::WASM32).union(TargetSupport::GPU)),
    b(187, "gpu_embedded_plan_opt", G, 1, 0b100, &["Text"], "Text", TargetSupport::HOST_JIT.union(TargetSupport::LLVM_AOT).union(TargetSupport::WASM32).union(TargetSupport::GPU)),
    b(188, "gpu_embedded_cuda_opt", G, 1, 0b100, &["Text"], "Text", TargetSupport::HOST_JIT.union(TargetSupport::LLVM_AOT).union(TargetSupport::WASM32).union(TargetSupport::GPU)),
    b(189, "gpu_embedded_stablehlo_opt", G, 1, 0b100, &["Text"], "Text", TargetSupport::HOST_JIT.union(TargetSupport::LLVM_AOT).union(TargetSupport::WASM32).union(TargetSupport::GPU)),
    b(190, "tg_host_unsupported", S, 1, 0b100, &["Text"], "Int", TS_JIT_AOT_WASM),
    b(191, "text_cstr_ptr", S, 1, 0b100, &["Text"], "Ptr[UInt8]", TS_JIT_AOT_WASM),
    b(192, "cstr_to_text", S, 1, 0b011, &["Any"], "Text", TS_JIT_AOT),
    b(193, "size_of", C, 0, 0b100, &[], "USize", TS_JIT_AOT_WASM),
    b(194, "align_of", C, 0, 0b100, &[], "USize", TS_JIT_AOT_WASM),
    b(195, "offset_of", C, 2, 0b100, &["Any", "Text"], "USize", TS_JIT_AOT_WASM),
    b(196, "null_ptr", S, 0, 0b100, &[], "MutPtr[Any]", TS_JIT_AOT_WASM),
    b(197, "ptr_is_null", S, 1, 0b100, &["Any"], "Bool", TS_JIT_AOT_WASM),
    b(198, "ptr_of", S, 1, 0b100, &["Any"], "Ptr[Any]", TS_JIT_AOT_WASM),
    b(199, "mut_ptr_of", S, 1, 0b100, &["Any"], "MutPtr[Any]", TS_JIT_AOT_WASM),
    b(200, "ptr_add", S, 2, 0b001, &["Any", "AnyInt"], "Any", TS_JIT_AOT_WASM),
    b(201, "ptr_read", S, 1, 0b001, &["Any"], "Any", TS_JIT_AOT_WASM),
    b(202, "ptr_write", S, 2, 0b001, &["Any", "Any"], "Int", TS_JIT_AOT_WASM),
    b(203, "c_fn_ptr", S, 1, 0b100, &["Any"], "Ptr[CVoid]", TS_JIT_AOT),
    b(204, "volatile_read", S, 1, 0b001, &["Any"], "Any", TS_JIT_AOT_WASM),
    b(205, "volatile_write", S, 2, 0b001, &["Any", "Any"], "Int", TS_JIT_AOT_WASM),
    b(206, "raw_alloc", S, 1, 0b011, &["AnyInt"], "MutPtr[UInt8]", TS_JIT_AOT),
    b(207, "raw_free", S, 2, 0b001, &["Any", "AnyInt"], "Int", TS_JIT_AOT),
    b(208, "raw_memcpy", S, 3, 0b001, &["Any", "Any", "AnyInt"], "MutPtr[UInt8]", TS_JIT_AOT),
    b(209, "raw_memset", S, 3, 0b001, &["Any", "AnyInt", "AnyInt"], "MutPtr[UInt8]", TS_JIT_AOT),
    b(210, "raw_memcmp", S, 3, 0b001, &["Any", "Any", "AnyInt"], "Int", TS_JIT_AOT),
    b(211, "thread_spawn", S, 1, 0b010, &["Any"], "Int", TS_JIT_AOT),
    b(212, "thread_join", S, 1, 0b000, &["AnyInt"], "Int", TS_JIT_AOT),
    b(213, "thread_sleep_ms", S, 1, 0b000, &["AnyInt"], "Int", TS_JIT_AOT),
    b(214, "thread_hw_concurrency", S, 0, 0b000, &[], "Int", TS_JIT_AOT),
    b(215, "task_spawn", S, 1, 0b010, &["Any"], "Int", TS_JIT_AOT),
    b(216, "task_join", S, 1, 0b000, &["AnyInt"], "Int", TS_JIT_AOT),
    b(217, "task_yield", S, 0, 0b000, &[], "Int", TS_JIT_AOT),
    b(218, "sched_workers", S, 0, 0b000, &[], "Int", TS_JIT_AOT),
    b(219, "sched_preemptions", S, 0, 0b000, &[], "Int", TS_JIT_AOT),
    b(220, "sched_steals", S, 0, 0b000, &[], "Int", TS_JIT_AOT),
    b(221, "sched_tasks_completed", S, 0, 0b000, &[], "Int", TS_JIT_AOT),
    b(222, "atomic_new", S, 1, 0b010, &["AnyInt"], "AtomicInt", TS_JIT_AOT),
    b(223, "atomic_load", S, 2, 0b000, &["AtomicInt", "AnyInt"], "Int", TS_JIT_AOT),
    b(224, "atomic_store", S, 3, 0b000, &["AtomicInt", "AnyInt", "AnyInt"], "Int", TS_JIT_AOT),
    b(225, "atomic_fetch_add", S, 3, 0b000, &["AtomicInt", "AnyInt", "AnyInt"], "Int", TS_JIT_AOT),
    b(226, "atomic_fetch_sub", S, 3, 0b000, &["AtomicInt", "AnyInt", "AnyInt"], "Int", TS_JIT_AOT),
    b(227, "atomic_cas", S, 4, 0b000, &["AtomicInt", "AnyInt", "AnyInt", "AnyInt"], "Bool", TS_JIT_AOT),
    b(228, "atomic_swap", S, 3, 0b000, &["AtomicInt", "AnyInt", "AnyInt"], "Int", TS_JIT_AOT),
    b(229, "mutex_new", S, 1, 0b010, &["Any"], "Mutex[Any]", TS_JIT_AOT),
    b(230, "mutex_lock", S, 1, 0b000, &["Any"], "Int", TS_JIT_AOT),
    b(231, "mutex_unlock", S, 1, 0b000, &["Any"], "Int", TS_JIT_AOT),
    b(232, "mutex_get", S, 1, 0b000, &["Any"], "Any", TS_JIT_AOT),
    b(233, "mutex_set", S, 2, 0b000, &["Any", "Any"], "Int", TS_JIT_AOT),
    b(234, "chan_new", S, 0, 0b010, &[], "Channel[Any]", TS_JIT_AOT),
    b(235, "chan_bounded", S, 1, 0b010, &["AnyInt"], "Channel[Any]", TS_JIT_AOT),
    b(236, "chan_send", S, 2, 0b000, &["Any", "Any"], "Bool", TS_JIT_AOT),
    b(237, "chan_try_send", S, 2, 0b000, &["Any", "Any"], "Bool", TS_JIT_AOT),
    b(238, "chan_recv", S, 1, 0b010, &["Any"], "Option[Any]", TS_JIT_AOT),
    b(239, "chan_try_recv", S, 1, 0b010, &["Any"], "Option[Any]", TS_JIT_AOT),
    b(240, "chan_close", S, 1, 0b000, &["Any"], "Int", TS_JIT_AOT),
    b(241, "weak_new", S, 1, 0b010, &["Any"], "Weak[Any]", TS_JIT_AOT_WASM),
    b(242, "weak_upgrade", S, 1, 0b010, &["Any"], "Option[Any]", TS_JIT_AOT_WASM),
    b(243, "weak_is_alive", S, 1, 0b000, &["Any"], "Bool", TS_JIT_AOT_WASM),
    b(244, "net_tcp_listen", S, 1, 0b000, &["Text"], "Int", TS_JIT_AOT),
    b(245, "net_tcp_local_port", S, 1, 0b000, &["AnyInt"], "Int", TS_JIT_AOT),
    b(246, "net_tcp_accept", S, 1, 0b000, &["AnyInt"], "Int", TS_JIT_AOT),
    b(247, "net_tcp_connect", S, 1, 0b000, &["Text"], "Int", TS_JIT_AOT),
    b(248, "net_set_nonblocking", S, 2, 0b000, &["AnyInt", "Bool"], "Bool", TS_JIT_AOT),
    b(249, "net_set_nodelay", S, 2, 0b000, &["AnyInt", "Bool"], "Bool", TS_JIT_AOT),
    b(250, "net_last_would_block", S, 0, 0b000, &[], "Bool", TS_JIT_AOT),
    b(251, "net_read", S, 2, 0b010, &["AnyInt", "AnyInt"], "Bytes", TS_JIT_AOT),
    b(252, "net_read_text", S, 2, 0b010, &["AnyInt", "AnyInt"], "Text", TS_JIT_AOT),
    b(253, "net_write", S, 2, 0b000, &["AnyInt", "Any"], "Int", TS_JIT_AOT),
    b(254, "net_write_text", S, 2, 0b000, &["AnyInt", "Text"], "Int", TS_JIT_AOT),
    b(255, "net_close", S, 1, 0b000, &["AnyInt"], "Int", TS_JIT_AOT),
    b(256, "net_udp_bind", S, 1, 0b000, &["Text"], "Int", TS_JIT_AOT),
    b(257, "net_udp_local_port", S, 1, 0b000, &["AnyInt"], "Int", TS_JIT_AOT),
    b(258, "net_udp_send_to", S, 3, 0b000, &["AnyInt", "Any", "Text"], "Int", TS_JIT_AOT),
    b(259, "net_udp_recv_from", S, 2, 0b010, &["AnyInt", "AnyInt"], "Bytes", TS_JIT_AOT),
    b(260, "net_udp_last_peer", S, 0, 0b010, &[], "Text", TS_JIT_AOT),
    b(261, "net_dns_lookup", S, 1, 0b010, &["Text"], "List[Text]", TS_JIT_AOT),
    b(262, "net_unix_listen", S, 1, 0b000, &["Text"], "Int", TS_JIT_AOT),
    b(263, "net_unix_accept", S, 1, 0b000, &["AnyInt"], "Int", TS_JIT_AOT),
    b(264, "net_unix_connect", S, 1, 0b000, &["Text"], "Int", TS_JIT_AOT),
    b(265, "reactor_new", S, 0, 0b000, &[], "Int", TS_JIT_AOT),
    b(266, "reactor_add", S, 4, 0b000, &["AnyInt", "AnyInt", "AnyInt", "AnyInt"], "Bool", TS_JIT_AOT),
    b(267, "reactor_del", S, 2, 0b000, &["AnyInt", "AnyInt"], "Bool", TS_JIT_AOT),
    b(268, "reactor_wait", S, 3, 0b010, &["AnyInt", "AnyInt", "AnyInt"], "List[Int]", TS_JIT_AOT),
    b(269, "reactor_close", S, 1, 0b000, &["AnyInt"], "Int", TS_JIT_AOT),
    b(270, "time_now_ms", S, 0, 0b000, &[], "Int", TS_JIT_AOT),
    b(271, "time_now_ns", S, 0, 0b000, &[], "Int", TS_JIT_AOT),
    b(272, "time_unix_secs", S, 0, 0b000, &[], "Int", TS_JIT_AOT),
    b(273, "time_local_offset_secs", S, 0, 0b000, &[], "Int", TS_JIT_AOT),
    b(274, "simd_f32x4_new", S, 4, 0b100, &["Float32", "Float32", "Float32", "Float32"], "Float32x4", TS_JIT_AOT_WASM),
    b(275, "simd_f32x4_splat", S, 1, 0b100, &["Float32"], "Float32x4", TS_JIT_AOT_WASM),
    b(276, "simd_f32x4_lane", S, 2, 0b100, &["Float32x4", "AnyInt"], "Float32", TS_JIT_AOT_WASM),
    b(277, "simd_f32x4_binop", S, 3, 0b100, &["Float32x4", "Float32x4", "AnyInt"], "Float32x4", TS_JIT_AOT_WASM),
    b(278, "simd_f32x4_fma", S, 3, 0b100, &["Float32x4", "Float32x4", "Float32x4"], "Float32x4", TS_JIT_AOT_WASM),
    b(279, "simd_f32x4_reduce_sum", S, 1, 0b100, &["Float32x4"], "Float32", TS_JIT_AOT_WASM),
    b(280, "simd_f32x4_dot", S, 2, 0b100, &["Float32x4", "Float32x4"], "Float32", TS_JIT_AOT_WASM),
    b(281, "simd_f64x4_new", S, 4, 0b100, &["Float", "Float", "Float", "Float"], "Float64x4", TS_JIT_AOT_WASM),
    b(282, "simd_f64x4_splat", S, 1, 0b100, &["Float"], "Float64x4", TS_JIT_AOT_WASM),
    b(283, "simd_f64x4_lane", S, 2, 0b100, &["Float64x4", "AnyInt"], "Float", TS_JIT_AOT_WASM),
    b(284, "simd_f64x4_binop", S, 3, 0b100, &["Float64x4", "Float64x4", "AnyInt"], "Float64x4", TS_JIT_AOT_WASM),
    b(285, "simd_f64x4_fma", S, 3, 0b100, &["Float64x4", "Float64x4", "Float64x4"], "Float64x4", TS_JIT_AOT_WASM),
    b(286, "simd_f64x4_reduce_sum", S, 1, 0b100, &["Float64x4"], "Float", TS_JIT_AOT_WASM),
    b(287, "simd_f64x4_dot", S, 2, 0b100, &["Float64x4", "Float64x4"], "Float", TS_JIT_AOT_WASM),
    b(288, "simd_i32x4_new", S, 4, 0b100, &["Int32", "Int32", "Int32", "Int32"], "Int32x4", TS_JIT_AOT_WASM),
    b(289, "simd_i32x4_splat", S, 1, 0b100, &["Int32"], "Int32x4", TS_JIT_AOT_WASM),
    b(290, "simd_i32x4_lane", S, 2, 0b100, &["Int32x4", "AnyInt"], "Int32", TS_JIT_AOT_WASM),
    b(291, "simd_i32x4_binop", S, 3, 0b100, &["Int32x4", "Int32x4", "AnyInt"], "Int32x4", TS_JIT_AOT_WASM),
    b(292, "simd_i32x4_reduce_sum", S, 1, 0b100, &["Int32x4"], "Int32", TS_JIT_AOT_WASM),
    b(293, "simd_i64x4_new", S, 4, 0b100, &["Int", "Int", "Int", "Int"], "Int64x4", TS_JIT_AOT_WASM),
    b(294, "simd_i64x4_splat", S, 1, 0b100, &["Int"], "Int64x4", TS_JIT_AOT_WASM),
    b(295, "simd_i64x4_lane", S, 2, 0b100, &["Int64x4", "AnyInt"], "Int", TS_JIT_AOT_WASM),
    b(296, "simd_i64x4_binop", S, 3, 0b100, &["Int64x4", "Int64x4", "AnyInt"], "Int64x4", TS_JIT_AOT_WASM),
    b(297, "simd_i64x4_reduce_sum", S, 1, 0b100, &["Int64x4"], "Int", TS_JIT_AOT_WASM),
    b(298, "simd_u8x16_splat", S, 1, 0b100, &["UInt8"], "UInt8x16", TS_JIT_AOT_WASM),
    b(299, "simd_u8x16_lane", S, 2, 0b100, &["UInt8x16", "AnyInt"], "UInt8", TS_JIT_AOT_WASM),
    b(300, "simd_u8x16_set_lane", S, 3, 0b100, &["UInt8x16", "AnyInt", "UInt8"], "UInt8x16", TS_JIT_AOT_WASM),
    b(301, "simd_u8x16_binop", S, 3, 0b100, &["UInt8x16", "UInt8x16", "AnyInt"], "UInt8x16", TS_JIT_AOT_WASM),
    b(302, "simd_u8x16_reduce_sum", S, 1, 0b100, &["UInt8x16"], "Int", TS_JIT_AOT_WASM),
    b(303, "simd_bytes_cmpeq_mask16", S, 3, 0b100, &["Any", "AnyInt", "AnyInt"], "Int", TS_JIT_AOT_WASM),
    b(304, "simd_bytes_cmplt_mask16", S, 3, 0b100, &["Any", "AnyInt", "AnyInt"], "Int", TS_JIT_AOT_WASM),
    b(305, "simd_bytes_cmpgt_mask16", S, 3, 0b100, &["Any", "AnyInt", "AnyInt"], "Int", TS_JIT_AOT_WASM),
    b(306, "simd_u8x16_load_bytes", S, 2, 0b100, &["Any", "AnyInt"], "UInt8x16", TS_JIT_AOT_WASM),
    b(307, "simd_u8x16_cmpeq_mask", S, 2, 0b100, &["UInt8x16", "AnyInt"], "Int", TS_JIT_AOT_WASM),
    b(308, "simd_u8x16_cmpeq_vec_mask", S, 2, 0b100, &["UInt8x16", "UInt8x16"], "Int", TS_JIT_AOT_WASM),
    b(309, "simd_u8x16_cmplt_mask", S, 2, 0b100, &["UInt8x16", "AnyInt"], "Int", TS_JIT_AOT_WASM),
    b(310, "simd_u8x16_shuffle", S, 2, 0b100, &["UInt8x16", "UInt8x16"], "UInt8x16", TS_JIT_AOT_WASM),
    b(311, "simd_f32x4_load", S, 2, 0b100, &["Any", "AnyInt"], "Float32x4", TS_JIT_AOT_WASM),
    b(312, "simd_f64x4_load", S, 2, 0b100, &["Any", "AnyInt"], "Float64x4", TS_JIT_AOT_WASM),
    b(313, "simd_f32x4_select", S, 3, 0b100, &["AnyInt", "Float32x4", "Float32x4"], "Float32x4", TS_JIT_AOT_WASM),
    b(314, "simd_f64x4_select", S, 3, 0b100, &["AnyInt", "Float64x4", "Float64x4"], "Float64x4", TS_JIT_AOT_WASM),
    b(315, "simd_f32x8_splat", S, 1, 0b100, &["Float32"], "Float32x8", TS_JIT_AOT_WASM),
    b(316, "simd_f32x8_from_halves", S, 2, 0b100, &["Float32x4", "Float32x4"], "Float32x8", TS_JIT_AOT_WASM),
    b(317, "simd_f32x8_load", S, 2, 0b100, &["Any", "AnyInt"], "Float32x8", TS_JIT_AOT_WASM),
    b(318, "simd_f32x8_lane", S, 2, 0b100, &["Float32x8", "AnyInt"], "Float32", TS_JIT_AOT_WASM),
    b(319, "simd_f32x8_binop", S, 3, 0b100, &["Float32x8", "Float32x8", "AnyInt"], "Float32x8", TS_JIT_AOT_WASM),
    b(320, "simd_f32x8_fma", S, 3, 0b100, &["Float32x8", "Float32x8", "Float32x8"], "Float32x8", TS_JIT_AOT_WASM),
    b(321, "simd_f32x8_reduce_sum", S, 1, 0b100, &["Float32x8"], "Float32", TS_JIT_AOT_WASM),
    b(322, "simd_f32x8_dot", S, 2, 0b100, &["Float32x8", "Float32x8"], "Float32", TS_JIT_AOT_WASM),
    b(323, "simd_f32x8_select", S, 3, 0b100, &["AnyInt", "Float32x8", "Float32x8"], "Float32x8", TS_JIT_AOT_WASM),
    b(324, "buf_push_int", S, 2, 0b110, &["Int", "Int"], "Int", TS_ALL),
    b(325, "net_has_reuseport_lb", S, 0, 0b000, &[], "Bool", TS_JIT_AOT),
    b(326, "task_spawn_async", S, 1, 0b010, &["Any"], "Int", TS_JIT_AOT),
    b(327, "sched_detaches", S, 0, 0b000, &[], "Int", TS_JIT_AOT),
    b(328, "sched_should_preempt", S, 0, 0b000, &[], "Bool", TS_JIT_AOT),
    b(329, "sched_enter_blocking", S, 0, 0b000, &[], "Int", TS_JIT_AOT),
    b(330, "sched_exit_blocking", S, 0, 0b000, &[], "Int", TS_JIT_AOT),
    b(331, "blocking_spawn", S, 1, 0b010, &["Any"], "Int", TS_JIT_AOT),
    b(332, "blocking_is_done", S, 1, 0b000, &["AnyInt"], "Bool", TS_JIT_AOT),
    b(333, "blocking_take", S, 1, 0b000, &["AnyInt"], "Int", TS_JIT_AOT),
    b(334, "net_dns_async_start", S, 1, 0b010, &["Text"], "Int", TS_JIT_AOT),
    b(335, "net_dns_async_take", S, 1, 0b000, &["AnyInt"], "List[Text]", TS_JIT_AOT),
    b(336, "net_tcp_connect_nb", S, 2, 0b000, &["Text", "AnyInt"], "Int", TS_JIT_AOT),
    b(337, "net_socket_error", S, 1, 0b000, &["AnyInt"], "Int", TS_JIT_AOT),
    b(338, "list_elem_stride", S, 1, 0b100, &["Any"], "Int", TS_JIT_AOT_WASM),
    // D-35: Formally verified raw-pointer atomic & static-address runtime primitives (unsafe, @mem.no_heap)
    b(339, "atomic_load_raw", S, 2, 0b001, &["Any", "AnyInt"], "Int", TS_ALL),
    b(340, "atomic_store_raw", S, 3, 0b001, &["Any", "AnyInt", "AnyInt"], "Int", TS_ALL),
    b(341, "atomic_xchg_raw", S, 3, 0b001, &["Any", "AnyInt", "AnyInt"], "Int", TS_ALL),
    b(342, "atomic_fetch_add_raw", S, 3, 0b001, &["Any", "AnyInt", "AnyInt"], "Int", TS_ALL),
    b(343, "atomic_fetch_sub_raw", S, 3, 0b001, &["Any", "AnyInt", "AnyInt"], "Int", TS_ALL),
    b(344, "atomic_cas_raw", S, 5, 0b001, &["Any", "AnyInt", "AnyInt", "AnyInt", "AnyInt"], "Bool", TS_ALL),
    b(345, "atomic_cas_val_raw", S, 5, 0b001, &["Any", "AnyInt", "AnyInt", "AnyInt", "AnyInt"], "Int", TS_ALL),
    b(346, "atomic_fence", S, 1, 0b001, &["AnyInt"], "Int", TS_ALL),
    b(347, "static_addr", S, 1, 0b001, &["Any"], "MutPtr[Int]", TS_ALL),
    // Native C-ABI indirect function-pointer invocation primitives (unsafe, 0..=8 scalar/ptr args)
    b(348, "c_call_ptr", S, 1, 0b001, &["Any"], "Int", TS_JIT_AOT),
    b(349, "c_call_ptr_pair", S, 1, 0b011, &["Any"], "(Int, Int)", TS_JIT_AOT),
    // POSIX `*at` capability-safe filesystem primitives, full metadata & errno (`std.os.fs`)
    b(350, "sys_fs_last_errno", S, 0, 0b000, &[], "Int", TS_JIT_AOT),
    b(351, "sys_fs_errno_kind", S, 1, 0b100, &["AnyInt"], "Int", TS_JIT_AOT),
    b(352, "sys_fs_openat", S, 4, 0b000, &["AnyInt", "Text", "AnyInt", "AnyInt"], "Int", TS_JIT_AOT),
    b(353, "sys_fs_close_fd", S, 1, 0b000, &["AnyInt"], "Int", TS_JIT_AOT),
    b(354, "sys_fs_read_fd", S, 2, 0b010, &["AnyInt", "AnyInt"], "Bytes", TS_JIT_AOT),
    b(355, "sys_fs_write_fd", S, 2, 0b000, &["AnyInt", "Any"], "Int", TS_JIT_AOT),
    b(356, "sys_fs_lseek_fd", S, 3, 0b000, &["AnyInt", "AnyInt", "AnyInt"], "Int", TS_JIT_AOT),
    b(357, "sys_fs_fstatat_raw", S, 3, 0b010, &["AnyInt", "Text", "AnyInt"], "List[Int]", TS_JIT_AOT),
    b(358, "sys_fs_fstat_raw", S, 1, 0b010, &["AnyInt"], "List[Int]", TS_JIT_AOT),
    b(359, "sys_fs_symlinkat", S, 3, 0b000, &["Text", "AnyInt", "Text"], "Int", TS_JIT_AOT),
    b(360, "sys_fs_readlinkat", S, 2, 0b010, &["AnyInt", "Text"], "Text", TS_JIT_AOT),
    b(361, "sys_fs_linkat", S, 5, 0b000, &["AnyInt", "Text", "AnyInt", "Text", "AnyInt"], "Int", TS_JIT_AOT),
    b(362, "sys_fs_unlinkat", S, 3, 0b000, &["AnyInt", "Text", "AnyInt"], "Int", TS_JIT_AOT),
    b(363, "sys_fs_mkdirat", S, 3, 0b000, &["AnyInt", "Text", "AnyInt"], "Int", TS_JIT_AOT),
    b(364, "sys_fs_renameat", S, 4, 0b000, &["AnyInt", "Text", "AnyInt", "Text"], "Int", TS_JIT_AOT),
    b(365, "sys_fs_utimensat", S, 5, 0b000, &["AnyInt", "Text", "AnyInt", "AnyInt", "AnyInt"], "Int", TS_JIT_AOT),
    b(366, "sys_fs_ftruncate", S, 2, 0b000, &["AnyInt", "AnyInt"], "Int", TS_JIT_AOT),
    b(367, "sys_fs_readdir_fd", S, 1, 0b010, &["AnyInt"], "List[Text]", TS_JIT_AOT),
    // Condvar (with nanosecond timeout), sharded futex wait/notify & cross-thread atomic memory ops (`std.sync`)
    b(368, "sys_condvar_new", S, 0, 0b000, &[], "Int", TS_JIT_AOT),
    b(369, "sys_condvar_free", S, 1, 0b000, &["AnyInt"], "Int", TS_JIT_AOT),
    b(370, "sys_condvar_wait", S, 2, 0b000, &["AnyInt", "Any"], "Int", TS_JIT_AOT),
    b(371, "sys_condvar_wait_timeout_ns", S, 3, 0b000, &["AnyInt", "Any", "AnyInt"], "Bool", TS_JIT_AOT),
    b(372, "sys_condvar_notify_one", S, 1, 0b000, &["AnyInt"], "Int", TS_JIT_AOT),
    b(373, "sys_condvar_notify_all", S, 1, 0b000, &["AnyInt"], "Int", TS_JIT_AOT),
    b(374, "sys_atomic_wait32", S, 3, 0b001, &["Any", "AnyInt", "AnyInt"], "Int", TS_JIT_AOT),
    b(375, "sys_atomic_wait64", S, 3, 0b001, &["Any", "AnyInt", "AnyInt"], "Int", TS_JIT_AOT),
    b(376, "sys_atomic_notify", S, 2, 0b001, &["Any", "AnyInt"], "Int", TS_JIT_AOT),
    b(377, "sys_atomic_mem_load", S, 2, 0b001, &["Any", "AnyInt"], "Int", TS_JIT_AOT),
    b(378, "sys_atomic_mem_store", S, 3, 0b001, &["Any", "AnyInt", "AnyInt"], "Int", TS_JIT_AOT),
    b(379, "sys_atomic_mem_rmw", S, 4, 0b001, &["Any", "AnyInt", "AnyInt", "AnyInt"], "Int", TS_JIT_AOT),
    b(380, "sys_atomic_mem_cas", S, 4, 0b001, &["Any", "AnyInt", "AnyInt", "AnyInt"], "Int", TS_JIT_AOT),
    b(381, "sys_atomic_mem_fence", S, 1, 0b001, &["AnyInt"], "Int", TS_JIT_AOT),
    // Wave 5: Immortal-freeze RC primitives for zero-atomic-RC read-only sharing (`std.sync.Frozen[T]`)
    b(382, "rc_freeze_immortal", S, 1, 0b000, &["Any"], "Any", TS_JIT_AOT_WASM),
    b(383, "rc_is_immortal", S, 1, 0b100, &["Any"], "Bool", TS_JIT_AOT_WASM),
    // Wave 7A: D-01-compliant contextual bare-metal inline assembly & compiler memory barrier (unsafe, @mem.no_heap)
    b(384, "raw_asm", S, 1, 0b001, &["Text"], "Unit", TS_ALL),
    b(385, "asm_memory_barrier", S, 0, 0b001, &[], "Unit", TS_ALL),
    // Pit-of-Success Safe Runtime Primitives (`DEF-85` safe CLI argv, OS CSPRNG, `DEF-86a` constant-time barrier)
    b(386, "sys_args", S, 0, 0b010, &[], "List[Text]", TS_JIT_AOT),
    b(387, "sys_random_bytes", S, 1, 0b010, &["AnyInt"], "Bytes", TS_JIT_AOT),
    b(388, "ct_barrier_int", S, 1, 0b100, &["AnyInt"], "Int", TS_ALL),
    // Cross-platform graceful-shutdown signal primitives (`SIGINT`/`SIGTERM` on POSIX, `SetConsoleCtrlHandler` on Win32, stub on Wasm32)
    b(389, "sys_install_shutdown_signals", S, 0, 0b000, &[], "Bool", TS_JIT_AOT_WASM),
    b(390, "sys_shutdown_requested", S, 0, 0b000, &[], "Bool", TS_JIT_AOT_WASM),
    b(391, "sys_reset_shutdown_flag", S, 0, 0b000, &[], "Int", TS_JIT_AOT_WASM),
];

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn builtin_registry_parity_and_invariants() {
        let mut seen_names = BTreeSet::new();
        let core_set: BTreeSet<&str> = core_builtin_names().iter().copied().collect();

        for (idx, decl) in BUILTIN_DECLS.iter().enumerate() {
            assert_eq!(
                decl.id.0 as usize, idx,
                "BuiltinId must be dense and equal to slice index for `{}`",
                decl.name
            );
            assert!(
                seen_names.insert(decl.name),
                "duplicate builtin name `{}` in BUILTIN_DECLS",
                decl.name
            );
            assert_eq!(
                decl.param_types.len(),
                decl.arity,
                "arity mismatch for builtin `{}`: arity={} vs param_types={}",
                decl.name,
                decl.arity,
                decl.param_types.len()
            );
            assert!(
                !decl.ret_type.is_empty(),
                "empty return type for builtin `{}`",
                decl.name
            );
            assert_ne!(
                decl.targets,
                TargetSupport::NONE,
                "builtin `{}` has empty TargetSupport mask",
                decl.name
            );
            assert_eq!(
                builtin_decl_by_id(decl.id).map(|d| d.name),
                Some(decl.name),
                "builtin_decl_by_id round-trip failed for `{}`",
                decl.name
            );
            assert_eq!(
                lookup_builtin_decl(decl.name).map(|d| d.id),
                Some(decl.id),
                "lookup_builtin_decl round-trip failed for `{}`",
                decl.name
            );
            if decl.tier == BuiltinTier::Core {
                assert!(
                    core_set.contains(decl.name),
                    "Core builtin `{}` missing from core_builtin_names()",
                    decl.name
                );
            }
        }

        for core_name in &core_set {
            let decl = lookup_builtin_decl(core_name)
                .unwrap_or_else(|| panic!("core_builtin_names() entry `{}` missing from BUILTIN_DECLS", core_name));
            assert_eq!(
                decl.tier,
                BuiltinTier::Core,
                "core_builtin_names() entry `{}` does not have BuiltinTier::Core",
                core_name
            );
        }
    }
}

