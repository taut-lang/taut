# 05 — 内存模型、无栈并发、多端编译与编译器实现路线

> **历史设计文档说明**：本文为 Taut 内存模型与多端编译器的早期设计文档；现行实现细节请以 [README.md](../README.md) 与 [ADR 架构决策集](adr/) 为准。  
> 本章严格依据 [ADR-0001 (D03, D04, D08, D09, D11, D13)](adr/0001-architecture-decisions.md) 定稿，融合早期语言研究 `lang-research` 对 Perceus、Goose 数据栈与区域回收的实测结论，以及对 Goose 硬限制的彻底规避方案。  
> **效率标杆**：开发期编译速度对标 **Go / Zig**，发布期执行性能对标 **Rust / C**，同时无缝支撑 **原生服务端 + Wasm 前端 + 移动端/桌面 C-ABI + 无 MMU 嵌入式**。

---

## 1. 内存模型：MVS + Perceus 无限制基座 + 透明 Tier-2 区域优化

### 1.1 语言层语义：默认可变值语义（MVS）+ 局部 `inout`（零 `'a` 标注）

1. **所有普通值（标量、`record`、`enum`、`Text`、`List`、`Map`）均为逻辑值语义**：
   - `let b = a` 逻辑独立，修改 `b` 永不影响 `a`；**零共享可变别名**，不仅杜绝隐蔽篡改，还直接让形式化验证复杂度下降 ~10×。
2. **原地修改通过调用点 `inout` 表达（零 Rust `'a` 生命周期注解）**：
   - 普通参数默认只读借用；原地修改声明 `fn push[T](inout xs List[T], item T)`；
   - 静态局部排他性检查（Law of Exclusivity）禁止把重叠可变路径同时传给两个 `inout` 参数；借用不存入普通 `record`，彻底免除生命周期参数传播。
3. **自动最后使用转移（Last-Use Move）**：编译器自动检测值在传参/赋值后不再读取，直接零拷贝转移所有权，无需满屏手写 `.clone()`。

### 1.2 应对 Goose 限制的核心架构决策（[ADR-0001 D09](adr/0001-architecture-decisions.md)）

`lang-research` 对 Goose 内存模型的实测明确暴露了 6 大硬限制：**递归不能保留可增长局部数据、无逃逸闭包/函数指针、强依赖大块虚拟地址预留（无法跑在 Wasm 32 位线性内存或无 MMU 嵌入式上）、长容器无法独立回收中间空洞、池复用存在 ABA 身份漏洞、全程序栈编号分配影响增量编译速度**。

因此 Taut **绝不把 Goose 数据栈作为语言层硬语义限制**，而是彻底反转主次关系：

```mermaid
flowchart LR
    V["逻辑值 (MVS)\n无递归/闭包/Wasm 限制!"] --> A{"局部/摘要逃逸分析"}
    A -->|"Tier 1: 小定长值\n(Date, Amount, 标量)"| T1["原生栈 / 寄存器\n精化谓词证明后 100% 擦除, 零开销"]
    A -->|"Tier 2 (透明后端优化):\n局部可证明非递归、非逃逸的\n请求/解析/临时动态缓冲"| T2["分块池化 Bump 区域 (Chunked Slab Arena)\n线程局部 Slab 池 0 malloc, 退出 O(1) 复位\n原生+Wasm+无MMU 全兼容 (64位服务端可选 VM 页归还)"]
    A -->|"Tier 3 (无限制语义基座):\n递归、逃逸闭包、返回值、\n跨作用域容器与共享快照"| T3["Perceus 精确引用计数 + 唯一引用原地复用 (COW/FBIP)\n独占(rc==1) O(1) 原地改写不拷贝; 共享时写时复制\n普通 MVS 为无环 DAG → 零循环泄漏, 无 STW GC!"]
```

- **绝不因优化失败而拒绝用户程序**：当某个缓冲区在递归中增长或被逃逸闭包捕获时，编译器自动、语义透明地交由 **Tier 3（Perceus RC + 原地复用）** 处理，普通业务代码享受 100% 语言自由度；
- **热点确定性硬契约（`@mem.no_heap` / `@mem.fip`）**：对性能关键路径（编解码、协议解析、交易撮合、帧合并器），开发者可显式标注 `@mem.no_heap` 或 `@mem.fip`（Fully In-Place）——编译器强制证明所有分配均落在 Tier 1/Tier 2 或 Perceus 确定性原地复用，**违反即硬编译报错（绝不像 Koka 那样仅报警告）**；
- **长期可变循环图显式边界 `Store[T]`**：需要表达 DOM/AST 编辑器、ECS 或长寿命带环对象图时，使用 `Store[T]` + **不可回绕代次句柄 `Handle[StoreTag, T]`**（耗尽代次即冻结槽位，彻底修复 Goose 池的 ABA 身份漏洞）+ **短访问阶段 `phase(store)`**（延迟提交删除/压缩，静态禁止视图逃逸或在 `phase` 内 `.await` 挂起）。

### 1.3 资源清理与内存回收正交解耦

文件句柄、网络连接、数据库事务、线性协议令牌（`AdmittedAttempt`）标注为 `linear` / `MustUse`，由词法 `scoped` / `defer` 在正常返回、错误传播（`?`）与任务取消路径上严格 LIFO 确定性清理。

### 1.4 MVS + Perceus RC 的 5 类实战痛点与人体工学补齐设计

在纯 Taut 编写 `kova`（7 万行编译器）、`wasmvm`（3.4 万行 Wasm 3.0 JIT+WASI 引擎）与 `taut-rt`（370 导出运行时）的真实工程锤炼中，MVS + Biased-RC 已验证无需全局追踪式 GC，但同时也精准暴露了 **5 类结构性痛点**。Taut 采用**人体工学优先、零 GC 污染**的方案逐一封口：

| # | MVS + Perceus 真实痛点 | 根因本质 | 推荐的人体工学解法（语法 / 编译器 / 标准库协同） | 状态 |
| --- | --- | --- | --- | --- |
| **1** | **嵌套大容器的“隐式 CoW 性能悬崖”**（如 `var b = inst.memories[0].data` 后忘记清空原槽，导致热循环每次写触发整块 64 KiB CoW 拷贝，慢几十倍） | 唯一性检查（`rc == 1`）是动态的，缺少原地借用路径与零拷贝移出原语 | ① **Hylo 式字段/下标 `inout` 路径投影**：直接写 `write_u32_le(inout inst.memories[0].data, ...)` 或 `mutate_slot(inout a.b.c)`，编译器自动降级为独占原地借用/回写（彻底消灭手写 4 行 `swap-out` 模板）；<br>② **零拷贝移出/交换原语**：`std.mem.take(inout x, empty)`、`std.mem.swap(inout a, inout b)` 保证 `rc == 1` 无缝交接；<br>③ **CoW 可观测与契约**：支持 `TAUT_TRACE_COW=1`（按阈值打印触发 CoW 的函数/字节数）及 `@mem.no_cow` 契约 | 规划补齐（Wave 5 优先） |
| **2** | **任意可变循环图**（DOM/UI 树双向指针、CFG 回边、Observer 双向订阅） | MVS 值语义天然为无环树/DAG，纯 RC 遇环会泄漏，`Weak` 手写繁琐 | 提供带不可回绕世代号的 **`std.collections.Store[T]` + `Handle`**（类似 Vale 世代引用但零全局税），配套简洁索引语法与作用域批量回收；需要图结构时显式使用句柄表而非指针环 | `Store[T]`/`Handle` 已落地，持续优化易用性 |
| **3** | **多线程读多写少共享对象的原子 RC 缓存行乒乓**（路由表、共享配置、共享 AST） | Biased-RC 解决了单线程热路径，但跨线程升级为 Shared-RC 后高频读传递仍触发 `atomic_fetch_add/sub` 导致 MESI 抖动 | ① **`std.sync.Frozen[T]` / `RC_IMMORTAL` 只读冻结**：将已构造完毕的只读对象图一次性标记为不朽态（`taut_rc_inc`/`dec` 单分支跳过原子 RMW，并发读彻底零缓存行写入）；<br>② 配合 **`Slice[T]`** 零拷贝视图与结构化并发借用，跨线程只传只读视图不增减 RC | 规划补齐（Wave 5） |
| **4** | **海量朝生暮死小对象分配开销 & 百万节点级联析构停顿（Cascading Drop）** | RC 需对 99% 死对象逐个 `rc_dec`/`free`；深树同步递归释放会阻塞线程并有爆栈风险 | ① **编译器扁平化**：`[T; N]` 定长栈数组 + `TAG_LIST_FLAT_POD` 紧凑记录 + `TAG_LIST_FLAT_I32/POD` 扁平 `List[Enum]`（消灭 80%+ 堆小对象）；<br>② **`linear record ScratchArena`（Scoped Bump Arena）**：请求/解析/帧级 1 指令 bump 分配，退出 O(1) 整块复位，编译期 `E0821` 保证零泄漏与不逃逸；<br>③ **迭代工作队列释放**：对深递归 RC 释放改用有界迭代栈/工作队列，杜绝百万深链爆栈 | ① 已落地；②③ 规划补齐（Wave 5） |
| **5** | **在 Taut 内实现自带循环对象堆的客体运行时**（如 Wasm GC、JS/Python VM） | 客体语言允许任意对象环，不能依赖宿主语言 RC | 作为**库/子系统级局部 GC**构建在 `std.os.vmem.VirtualRegion` / 线性数组之上（Mark-Sweep / Moving Collector 仅管理客体堆），宿主 Taut 代码自身保持 0 GC | 架构边界已验证（`wasmvm`） |

---

## 2. 显式效应系统与无栈结构化并发（[ADR-0001 D04](adr/0001-architecture-decisions.md)）

### 2.1 轻量显式效应与效应多态

| 效应 | 含义 | 编译与验证意义 |
| --- | --- | --- |
| `pure` | 无外部 I/O、无非确定性、无全局可变态（允许局部 `var`） | 可在精化谓词、CTFE、L0/L1/L2 证明中安全调用 |
| `io[Cap]` | 显式声明外部能力（`Fs` / `Net` / `Clock` / `Db` / `Env`） | 防止三方库或 AI 代码偷跑隐蔽 I/O；支持确定性受控时钟/故障注入测试 |
| `async` | 可能挂起等待异步完成 | 精确追踪挂起点，**静态禁止在 `mutate`、持锁、`phase(store)` 内 `.await`** |
| `unsafe` | C FFI / 裸指针等不安全边界 | 独立隔离并记入 Build Receipt 审计清单，禁止污染 `proved` 证明闭包 |

通过**效应多态（Effect Polymorphism）**，高阶集合函数（如 `list.map` / `list.filter`）自动透传回调的效应，大幅缓解传统 `async` 函数染色痛点。

### 2.2 统一无栈协程（Stackless MIR State Machine）

- **全平台一套机制**：在 MIR 层把 `async fn` 降级为紧凑类型化状态机，**零虚拟内存页预留依赖**——原生高并发 Gateway/Worker、浏览器 Wasm 前端协调器、iOS/Android 嵌入库与无 MMU 嵌入式共用完全一致的异步语义；
- **天然无数据竞争**：默认 MVS 不可变快照跨任务只读共享零深拷贝；封闭数据所有权通过 `move` 跨任务零拷贝移交；结构化 `task.scope` 强制子任务在作用域退出前完成或取消并排空清理。

---

## 3. 编译期计算与只读反射

- **`comptime` 纯求值**：任何 `pure` 函数可在编译期执行（驱动 `Date` 字面量验证、正则 DFA 编译、协议约束求解）；
- **只读 Schema 反射**：严格遵守 `pub` 可见性，允许纯源码编写零反射 JSON/Binary/SQL Codec、SQL `CHECK` 翻译器、属性测试生成器与协议适配描述符；
- **受控构建输入**：所有编译期文件读取自动绑定为 tracked inputs，进入增量缓存与 Build Receipt。

---

## 4. 编译器工程架构与多端统一产物（[ADR-0001 D08 & D11](adr/0001-architecture-decisions.md)）

### 4.1 初始技术栈：Rust + Salsa + Cranelift(Dev/Wasm) + LLVM(Release)

```mermaid
flowchart LR
    SRC[".taut 源文件 (Taut 简洁语法)\n+ taut.evolution.lock"] --> LEX["无损容错 Parser (Salsa Query)"]
    LEX --> HIR["HIR (名称/可见性/@evolve.schema 身份)"]
    HIR --> THIR["THIR (精化类型/效应/线性令牌)"]
    THIR --> VIR["VIR (Verification & Protocol IR)\n• L0 <1ms 抽象域  • L1 增量 SMT\n• L2-a Ghost/Lemma  • L2-b 双引擎 modelcheck"]
    THIR --> EVO["Evolution Engine\n(SMT 兼容矩阵 / 双向透镜 / 能力子集)"]
    VIR --> MIR["MIR (MVS 降级 / 无栈协程状态机 /\nTier-2 分块区域优化 / Perceus RC 复用)"]
    MIR --> DEV["Dev & Wasm Backend: Cranelift\n(原生 Dev <150ms + Web Wasm + 薄 TS 胶水)"]
    MIR --> REL["Release Backend: LLVM\n(原生服务端 O2/O3 + iOS/Android/Desktop C-ABI)"]
```

- **为什么前期不急于自举？** 吸取早期原型过早自举的教训：在验证分层、MVS/Perceus、双层演化与协议验证彻底稳定前，用 Rust 保持极高迭代速度和增量编译体验；待核心能力经真实服务检验后再推进分阶段自举（M4）。
- **多端统一二进制核（[ADR-0001 D08](adr/0001-architecture-decisions.md)）**：
  - Web 前端：编译为 **Wasm + 自动生成的薄 TypeScript 类型胶水**（配合声明式 `33ms` 帧合并，跨 Wasm↔JS 边界每秒仅 ~30 次极小 Patch）；
  - iOS / macOS / Android / Desktop：编译为 **Native C-ABI 静态库 + 自动生成的薄 Swift / Kotlin 强类型绑定**；四端 100% 运行同一份经验证的 `SyncCoordinator` 与增量融合状态机。

---

## 5. 分阶段实现路线（M0 → M4，[ADR-0001 D13](adr/0001-architecture-decisions.md)）

### M0 — 核心前端 + L0/L1 精化与契约 + Cranelift 纵向切片（6–8 周）
- **交付**：Rust Cargo Workspace + Taut 风格 Lexer/Parser/HIR/THIR/VIR；L0 进程内求解器（区间/同余/八边形/有界 CTFE）+ L1 常驻增量 Z3 + 反例反演器 + JSON 诊断；Cranelift 原生后端；标量精化、`Date` 跨字段记录、`Date.parse`、`mutate` 块、严格 Fail-Closed `requires`/`ensures`。
- **门禁**：`Date { year = 2024, month = 2, day = 29 }` 静态零检查通过，`2023-02-29` 编译期报错并指出 `29 <= 28`；`add_odds(Odd, Odd) Even` 零 Z3 毫秒级通过且汇编无冗余检查；接入 `xorshift32` 与 `Date` 批量校验的 C/Rust/Go/Zig 自动基准对照。

### M1 — MVS / Perceus 内存引擎 + 无栈协程 + 编译期反射派生（8–10 周）
- **交付**：MVS + `inout` 排他性检查 + **Perceus 精确引用计数与唯一引用原地复用**（实现 `List`/`Text`/`Map`/`enum`）；无栈协程状态机与显式效应多态（静态禁止 `mutate`/锁内 `.await`）；只读 Schema 反射自动派生 JSON 编解码与 SQL `CHECK`。
- **门禁**：独占 `List` 转换基准插桩验证 **0 次多余堆拷贝**，共享快照写入自动 COW；递归构建变长树与逃逸闭包全通过（验证彻底消除 Goose 限制）；100+ 负控用例 100% 拒绝。

### M2 — 双层演化引擎 + 双引擎协议模型检验（8–10 周）
- **交付**：`@evolve.schema` / `@evolve.field(N)` + `taut.evolution.lock` + Build Receipt；`taut evolve check`（Storage/Wire/API 三维 SMT 兼容矩阵 + 残差域 $\Delta$ + 少版本化能力子集推导）；一等 `evolution V1 <-> V2` 双向透镜四定律证明；**`taut modelcheck` 双引擎**（内置 Rust 有界状态探索器 + 一等 TLA+/Quint 导出 + 自动负控变异 + 实跑轨迹精化核验）。
- **门禁**：端到端跑通 `Order`（`amount >= 0` → `> 0` + `note`）升级/降级保留/新写入/故障恢复/再升级全链路；自动发现 `Date` 百年闰年修复反例 `1900-02-29`；用 `taut modelcheck` 验证标准库 `AttemptProtocol` 与 `FencedExecution` 切片并自动命中全部变异负控。

### M3 — 透明 Tier-2 区域优化 + `Store[T]` + 通用同步微内核 + 多端 Wasm/Native & LLVM Release（10–12 周）
- **交付**：透明 Tier-2 分块池化 Slab Arena 优化 + 硬报错 `@mem.no_heap`/`@mem.fip` + `Store[T]/Handle/phase`；标准库极简通用 `std.reconcile` & `std.sync`（分片单写者 + 双端硬 Fencing + 不可变 Turn DAG + 4 种可扩展 `SyncArchetype` + 声明式 `SessionMsgList` 响应式流与 `pacing`/`debounce`）；LLVM Release 后端 + Web Wasm/TS & Native Swift/Kotlin 单源构建。
- **门禁**：热点解析流水线开启 `@mem.no_heap` 实现工作区间 0 `malloc`；Release 执行追平 C/Rust（≤ 5%），Dev 单文件增量构建追平 Go/Zig（< 200ms）；端到端跑通多节点并发 `AgentSession`（双 Worker 抢占硬 Fencing 拦截 + `Interrupt` 切分支 + `LLM 流 → msg_list` Anti-Join 无闪烁交接 + Web Wasm 33ms 帧合并 + 模拟 IM 渠道节流与死流消除）。

### M4 — 生态固化、极小证明核验内核与自举评估
- 探索将关键 L1/L2 证明导出至极小独立核验内核；包管理器深度集成 `taut evolve check`；在多个生产级服务验证核心稳定后，评估分阶段自举。
