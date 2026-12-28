[English](../../THEORY.md) | **简体中文**

# 因果场与有控代数归约理论说明（Causal Fields & Controlled Algebraic Reduction）

本文档梳理支撑「资源配额守恒场」与「因果队列及延迟调度场」的底层代数结构、四层正交因果边界、模型前提假设及不适用场景。所有已验证结论均严格限定在对应 TLA+ 形式化规约与原型实测的参数边界内；尚未编写形式化规约或代码验证的扩展设想均单独标注。

---

## 零、证据等级与验证范围矩阵

依据仓库规范 [AGENTS.md](./AGENTS.md)，本文涉及的机制按实际证据等级严格区分为四类：

| 机制范围 | 证据等级 | 对应载体与边界 |
|---|---|---|
| 无主 $k=2$ 副本不可变落盘（$`N=3, f=1`$）、单实体 $`(\text{entity\_id}, \text{seq})`$ 执行与撤销双路径因果屏障、质量为 $1$ 的分片所有权单跳 `+2` 迟滞流转、零预言机代际围栏接管 + 线性一致下游汇点（`Sink`）在途互斥准入与条件原子终态仲裁（`SinkActivePendingInv`、`MonotoneSinkLatticeInv`）、代际下游 $C_{\max}$ 并发配额精确守恒与代际持久接收端轮次去重（`rx_permit_turn`、`PermitTurnDedupInv`）、单调撤销墓碑与副本作用域安全整桶回收 | **有界形式化穷举验证**（官方 Java `SANY2` + `TLC2`，8 个正向穷举切片 + 7 个单布尔开关翻转负对照，限定 $N=3, k=2, f=1$、单纪元 $`\text{gen} \in \{0,1\}`$ 及单候选节点上界 `ASSUME Cardinality(CrashableNodes) <= 1`；跨多候选节点的连续容错需扩展至多纪元模型） | [AXIOMS.md](./AXIOMS.md)、[formal/CausalQueueField.tla](../../formal/CausalQueueField.tla)、[results/tlc_verification.txt](../../results/tlc_verification.txt) |
| 全 4 消息、跨桶因果链、双可撤销任务、双并发配额（$`C_{\max}=2`$）与丢包/重复包/节点崩溃重启同时开启的联合模型，以及 3 消息跨阶段 `PERMIT_ACK(ready=TRUE)` 双桶配额轮次去重模型 | **有界深度随机轨迹抽样**（官方 `TLC2 -workers 5 -depth 100 -simulate num=5000`，三组配置共 `75,000` 条 `depth <= 100` 有界随机轨迹，不宣称每条抽样轨迹均抵达终态静默，共校验 `10,734,052` 个状态） | [formal/CausalQueueField_CombinedSim.cfg](../../formal/CausalQueueField_CombinedSim.cfg)、[formal/CausalQueueField_CombinedSim_Node2.cfg](../../formal/CausalQueueField_CombinedSim_Node2.cfg)、[formal/CausalQueueField_PermitTurnDedup_Sim.cfg](../../formal/CausalQueueField_PermitTurnDedup_Sim.cfg)、[results/tlc_verification.txt](../../results/tlc_verification.txt) |
| 标量与多维向量资源配额守恒场（有向边单调通量连续性方程、零全局时钟回波阻尼、无锁反饥饿与环形死锁收敛）、本地真盘刷盘 WAL 与鉴权 UDP 传输原型、两阶段坏盘冻结核销 | **关联仓库独立形式化验证与原型实测**（与本仓库队列协议分属两个独立子系统，跨系统衔接需本地原子 Outbox 或共享 WAL） | 关联仓库 `causal-fields/conservation-field` |
| 键控已消费请求集（`Keyed ConsumedSet`）封口标量化、分段统计半环多级归约、因果视界待定终局决胜函数 | **理论探讨与工程设计设想**（尚未编写 TLA+ 规约或工程代码，本文仅陈述其代数充要条件与退化边界） | 本文第二节基底 4、第四节第 2 小节 |

---

## 一、问题背景：过早标量化造成的信息丢失

在存在丢包重传、超时重试与节点故障转移的异步网络中，「高并发无锁更新」与「精确状态一致性」之间的冲突，很大程度上源于在活跃并发窗口内**过早将离散事件压缩为无身份标量（如直接执行原地覆写 `count <- count + 1`）**。

当两次独立请求被直接累加并覆写为单个标量寄存器 `2` 时，系统不可逆地丢弃了两类信息：

1. **操作数身份（Operand Identity）**：究竟是哪两个源端请求标识（$`\text{req\_id}_a, \text{req\_id}_b`$）产生了这两次状态变更；
2. **空间、因果与时间桶坐标（Positional Coordinates）**：每次变更发生在哪个节点 $i$、归属哪个实体标识 $e$ 的第几步因果序号 $s$、位于哪个离散到期时间桶 $b$。

一旦上述身份与坐标在重试尚未收敛的窗口内被提前抹去，当任意节点收到一条超时重传请求时，仅凭标量 `2` 无法区分「已计入 `2` 的历史重放」与「全新的第 3 次有效请求」。为弥补过早标量化带来的歧义，系统往往只能在写入热路径引入单主串行日志或跨节点互斥锁。

本文讨论的协议设计遵循两阶段原则：

```math
\text{活跃窗口保留身份与坐标（无锁单调传播与守恒流转）} \;\xrightarrow{\;\text{局部因果切面封口闭合}\;}\; \text{按代数前置条件归约回收历史明细}
```

- **封口前保留操作坐标**：在网络重传、并发转移与延迟等待尚未完结的活跃窗口内，保留请求身份、实体因果序号、有向边累积通量与桶编号，使热路径状态传播摆脱跨实体全局锁；
- **封口后按边界有控归约**：当某个离散时间桶被局部屏障证明「写入口已截止、本地副本分片已全部终态结算、且存活未围栏对端均已确认传播」后，立即物理摘除该桶的分片载荷与墓碑集合。需要如实指出的是：整桶回收将**单节点桶历史水位**压缩为 $O(1)$ 单个整数 `gc_watermark[i]`，但为支撑跨桶因果顺序，**活跃实体的最新结算游标 `known_seq[i][e]` 仍需占用 $O(|E_{\text{active}}|)$ 空间**（见基底 4）。

---

## 二、四项代数与协议构造基底

### 基底 1：单调并半格与线性一致互斥终态仲裁的严格区分

在分布式协议设计中，必须严格区分**真正满足并半格公理的传播状态**与**互斥终态之间的条件原子仲裁**，二者不可混为一谈：

1. **队列层单调并半格 $(S, \sqcup)$**：
   以下三类本地与跨副本同步状态构成满足交换律（$`x \sqcup y = y \sqcup x`$）、结合律（$`(x \sqcup y) \sqcup z = x \sqcup (y \sqcup z)`$）与幂等律（$`x \sqcup x = x`$）的单调并半格：
   - **撤销意图墓碑集合**：$`\text{tombstones}[i] \leftarrow \text{tombstones}[i] \cup \{m\}`$（以集合并 $\cup$ 为上确界算子，记录撤销意图，不直接等同于最终仲裁结果）；
   - **本地已结算消息集合**：$`\text{settled\_msgs}[i] \leftarrow \text{settled\_msgs}[i] \cup \{m\}`$；
   - **单实体已知结算游标**：$`\text{known\_seq}[i][e] \leftarrow \max(\text{known\_seq}[i][e], s)`$（以 $\max$ 为上确界算子）。

   上述状态在乱序、重传与多跳同步下无需中心锁即可单调收敛。

2. **下游汇点互斥终态仲裁（非并半格，依赖线性一致条件原子转移）**：
   单条任务在下游汇点（`Sink`）的生命周期状态空间为 $`\{\text{Pending}, \text{Executed}, \text{Cancelled}\}`$。其中 $\text{Pending} \prec \text{Executed}$ 且 $\text{Pending} \prec \text{Cancelled}$，但 **$`\text{Executed}`$ 与 $\text{Cancelled}$ 是互斥且不可比较的两个吸收终态，不存在最小上界 $\text{Executed} \sqcup \text{Cancelled}$**。
   因此，当「桶到期执行（`StartExec`/`FinishExec`）」与「到期后并发撤销（`SuppressCancelled`/`IssueCancel`）」发生竞态，或在节点超时接管后出现旧代重派发时，**单靠无协调并半格无法在分区两侧各自独立裁决出唯一终态**。协议在架构上显式依赖一个**共享的线性一致下游仲裁汇点（Linearizable Downstream `Sink`）**，按三类动作分别校验代际围栏、在途互斥与条件原子状态转移（Conditional Atomic Transition / CAS）：
   - **执行准入（`StartExec`）**：校验调用方代际围栏（$`\text{node\_gen}[i] = \text{sink\_gen} \land i \neq \text{sink\_fenced}`$）与前驱因果屏障后，仅当 $`\text{sink\_state}[m] = \text{Pending}`$ 且不存在同消息在途执行（$`\neg\exists \text{req} \in \text{sink\_active} : \text{req.msg} = m`$）时，才将执行令牌准入 `sink_active` 并占用本地在途配额 `node_inflight`；若 $`\text{sink\_state}[m] \neq \text{Pending}`$（已处于吸收终态），汇点保持 `sink_active` 与 `node_inflight` 不变并返回已结算游标 `sink_seq[e]` 供节点本地结清；
   - **执行完结（`FinishExec`）**：要求持有匹配的活跃执行令牌 $`\text{req} \in \text{sink\_active}`$ 且令牌代际围栏有效（$`\text{req.gen} = \text{sink\_gen} \land \text{req.node} \neq \text{sink\_fenced}`$），在 $`\text{sink\_state}[m] = \text{Pending}`$ 下原子跃迁至 $\text{Executed}$（产生 $1$ 次下游副作用并推进 `sink_seq[e]`），同时从 `sink_active` 移除该令牌；
   - **撤销终态落定（`SuppressCancelled` / `IssueCancel`）**：仅当桶已成熟（$`\text{MsgBucket}(m) \le \text{mature\_bucket}`$）、代际围栏有效、$`\text{sink\_state}[m] = \text{Pending}`$、当前无在途执行（$`\neg\exists \text{req} \in \text{sink\_active} : \text{req.msg} = m`$）且前驱因果屏障已结清（$`\text{sink\_seq}[e] \ge \text{MsgSeq}(m) - 1`$）时，才原子跃迁至 $\text{Cancelled}$ 并推进 `sink_seq[e]`；
   - **吸收不动点**：一旦进入 $\text{Executed}$ 或 $\text{Cancelled}$，该状态即成为吸收不动点（Absorbing Fixed Point），后续任何迟到重放均不会重新进入 `sink_active` 或产生额外副作用（`sink_effect_count[m] <= 1`）。

### 基底 2：带坐标的守恒律与时钟假设边界

受总量上限约束的资源不表示为共享无坐标计数器，而是展开在显式坐标上维护离散守恒关系：

- **空间有向边单调通量守恒**（关联仓库 `conservation-field`）：节点 $i$ 的本地可用额度由初始禀赋 $Q_i^0$、本地已提交扣减 $c_i$ 与有向边单调累积收发通量决定：

  $`\displaystyle a_i = Q_i^0 - c_i + \sum_{k \neq i} \text{recv}_{i \leftarrow k} - \sum_{j \neq i} \text{sent}_{i \to j}, \quad 0 \le \text{recv}_{j \leftarrow i} \le \text{sent}_{i \to j}`$

  网络在途报文对应非负在途通量 $`\text{sent}_{i \to j} - \text{recv}_{j \leftarrow i} \ge 0`$，丢包只会暂时冻结在途份额而不会凭空放大总额。
- **质量为 1 的分片所有权守恒**（本仓库场 A，`StrictOwnershipConservationInv`）：在未围栏活跃纪元节点集合 $V_{\text{live}}$ 上，每条未决消息 $m$ 的本地持有质量与尚未被接收端合入的在途移交质量之和恒满足：

  $`\displaystyle \text{LiveOwnerMass}(m) + \text{LiveHandoffMass}(m) \le 1`$

  且当 $m$ 处于 $\text{Pending}$ 态、$`V_{\text{live}}`$ 内节点均已收敛至当前 `sink_gen` 时，该质量之和精确等于 $1$。节点间仅在满足离散积压差门槛 $`\text{ActiveOwnedCount}(i) \ge \text{obs\_owned}[i][j] + 2`$ 时移交单个分片，消除差值为 $1$ 时的往返振荡（注：v0.1 形式化规约基于静态初始桶 $0$ 持有量估计 `InitialOwnedCount` 验证单跳移交 `handoff_ver` $`\in \{0, 1\}`$，未建模持续动态负载广播下的多跳重平衡）。
- **代际作用域下游并发配额精确守恒**（本仓库场 B，`StrictPermitConservationInv`）：在当前有效代际节点集合 $`V_{\text{valid}} = \{i \in V : \text{node\_gen}[i] = \text{sink\_gen} \land \neg\text{fenced\_self}[i] \land i \neq \text{sink\_fenced}\}`$ 上，本地闲置配额、在途未收讫配额与下游正在执行的活跃请求数之和严格守恒：

  $`\displaystyle \text{IdleGenPermitSum} + \text{InFlightGenPermitSum} + |\text{sink\_active}| = C_{\max}`$

  从而在任意丢包、重传、节点崩溃与集中到期流量下严格保证 $`|\text{sink\_active}| \le C_{\max}`$。
- **时钟依赖的诚实区分**：上述三项守恒律（有向边配额守恒、分片所有权流转、$`C_{\max}`$ 并发配额守恒）均**完全不依赖物理墙钟同步**；但本仓库公理四的**延迟时间桶成熟推进（$`b \ge 1`$）在工程实现上依赖粗粒度物理时钟**，要求跨节点时钟偏斜严格小于桶封口安全裕度（$`|\Delta t_{\text{skew}}| < \Delta_{\text{seal}}`$），不可将「配额层零全局时钟」外推为「延迟调度层无需时钟约束」。

### 基底 3：局部可验证的副本作用域切面封口（Replica-Scoped Causal-Cut Closure）

为在不破坏单调安全性的前提下物理回收已完结历史，时间轴被划分为离散时间桶 $`\{0, 1, \dots, B_{\max}\}`$，节点 $i$ 仅在本地同时验证以下三项条件闭合时才将桶回收水位 `gc_watermark[i]` 从 $b - 1$ 推进至 $b$：

1. **桶写入封口**：$`b \le \text{mature\_bucket}`$ 且 $`\text{gc\_watermark}[i] = b - 1`$，桶 $b$ 不再接纳新分片写入；
2. **本地副本分片全部终态结清**：节点 $i$ 无桶 $b$ 的在途移交或活跃执行，且 `durable_chunks[i]` 中所有属于桶 $b$ 的本地副本分片均已进入 `settled_msgs[i]` 并释放 `owns[i][m]`；
3. **存活对端传播屏障闭合**：桶 $b$ 内由节点 $i$ 发起的所有 `SETTLE` 与 `TOMB` 同步均已获未围栏目标对端确认（或节点 $i$ 自身已被围栏且无活跃执行，在收齐副本结算确认后本地静默清理已结清桶）。

**副本作用域水位安全约束（`UnsettledReplicaDurabilityInv`）**：由于在 $k < N$ 副本拓扑下（如 $N = 3, k = 2$），节点 $\text{src}$ 的本地 `gc_watermark[src] >= b` **仅证明 $\text{src}$ 自身持有的桶 $b$ 副本已结清，并不代表 $\text{src}$ 从未持有过的其他分片 $m' \notin R^{-1}(\text{src})$ 已结清**。因此，被围栏或重启追赶的节点 $\text{dst}$ 在处理 `REJOIN_SYNC` 时，严禁凭非副本节点的 `gc_watermark` 直接删除本地未决 `durable_chunks[dst]`；仅当 $m \in \text{pkt.settled}$ 或 $\text{src} \in R(m) \land \text{MsgBucket}(m) \le \text{pkt.wm}$ 时才可将 $m$ 标记为已结算，随后由本地 `WholeBucketGC` 在桶内分片全部结清后安全摘除。

### 基底 4：封口后的有控归约与前置充要条件

切面闭合后，明细集合向紧凑摘要的归约映射 $\pi$ 取决于目标代数是**幂等半格**还是**非幂等加性结构**：

1. **因果队列场的「桶水位 + 活跃实体游标」归约（本仓库已形式化验证）**：
   桶 $b$ 闭合后，桶内分片载荷、撤销墓碑与逐消息同步槽全部物理摘除：
   - **桶历史维度**：压缩为单节点 $O(1)$ 单调整数 `gc_watermark[i] = b`。对入站增量数据报文（`HANDOFF`、`TOMB`、`SETTLE`），若发送方已被接收端标记为已围栏（`peer_fenced[dst][src] = TRUE`），接收端直接走围栏分支返回 `REJOIN_SYNC`；对未围栏发送方（`~peer_fenced[dst][src]`）且满足 $`\text{MsgBucket}(m) \le \text{gc\_watermark}[\text{dst}]`$ 的迟到重复报文，`HANDOFF` 与 `TOMB` 在入口保持桶内分片与墓碑集合不变并直接回复 `HANDOFF_ACK` / `TOMB_ACK`；迟到 `SETTLE` 同样绝不向已摘除桶重新写入 `durable_chunks`、`tombstones` 或 `settled_msgs`，但仍幂等清理匹配的 `pending_handoff[dst]`、按分量取 $\max$ 合并因果游标 `known_seq[dst][e]` 并回复 `SETTLE_ACK`，严格阻止僵尸复活（`NoZombieResurrectionInv`）；
   - **跨桶实体因果维度**：为使后续桶 $b' > b$ 中的同实体后继消息 $(e, s + 1)$ 在桶 $b$ 已被物理删除后仍能验证前驱已结清，节点必须保留按实体索引的因果游标 `known_seq[i][e]`，并在 `FENCE`、`FENCE_ACK` 与 `REJOIN_SYNC` 围栏控制报文中携带并按分量取 $\max$ 合并该游标向量（防止节点 $A$ 在回收桶 $0$ 后崩溃或接管时丢失跨桶前驱结算证据导致桶 $1$ 后继永久死锁）。该游标空间复杂度为 **$`O(|E_{\text{active}}|)`$**（正比于活跃实体数，而非无条件 $O(1)$；当实体集合无界增长时，工程上需配合实体空闲租约过期或纪元快照归档回收冷实体游标）。

2. **加性测度与半环归约的有限测度零交集 / 不相交充要条件（未验证扩展探讨）**：
   对一般非负可加测度 $\mu \ge 0$，在**有限测度前提 $\mu(X) < \infty, \mu(Y) < \infty$** 下，精确可加性 $\mu(X \cup Y) = \mu(X) + \mu(Y)$ 成立的**充要条件是交集测度为零（$`\mu(X \cap Y) = 0`$）**；当有限集合中每个离散元素均携带严格正有限权重（例如计入请求基数 $|X|$ 时每条元素权重为 $1 > 0$）时，$`\mu(X \cap Y) = 0`$ 退化为集合严格不相交（$`X \cap Y = \emptyset`$）。因此在目标摘要包含严格正权重计数或非幂等算术累加时，被归约明细集合必须在活跃窗口内先完成幂等去重并按不相交切面封口：
   - **键控已消费请求集（`Keyed ConsumedSet`）标量化的两项硬前提**（未编写 TLA+ 验证）：
     (a) *跨节点重试归属与显式释放凭据*：若客户端在超时未知结果时携带同一 `req_id` 先后重试了不同节点 $A$ 与 $B$，两节点可能各自在本地预留了 $1$ 单位配额；单纯集合并 $S_A \cup S_B$ 只能在事后同步时发现重复 `req_id`，**不能自动退回重复预留额度**——安全释放多余预留必须引入确定性胜出节点归属规则（如最低 `(timestamp, node_id)` 胜出）并签发绑定唯一凭据 ID 的一次性释放记录，严禁盲目做无幂等键的标量加回；
     (b) *全节点写入封口前提*：将窗口 $w$ 的请求 ID 集合压缩为不可逆标量消费计数 $c_i$ 前，必须确认**全集群所有持有配额的 $N$ 个节点（或经代际围栏闭合后的全体存活成员）均已封闭窗口 $w$ 且越过客户端最大重试周期**；若单个节点提前丢弃去重表而其他节点仍允许旧窗口重试路由流入，迟到重试将被误判为新请求。

---

## 三、「因果」的四层正交拆分与跨边界反例

为避免过度全局串行化或遗漏真实外部依赖，协议将「因果」严格拆分为职责正交的四层：

| 层级 | 状态对象 | 管辖职责 | 对应形式化性质 |
|---|---|---|---|
| **第 1 层：实体内因果偏序** | $`(\text{entity\_id}, \text{seq})`$、`known_seq`、`sink_seq` | 同一实体内状态演进的严格先后顺序；不同实体之间完全并发可交换 | `CausalOrderInv`：前驱 $(e, s-1)$ 未终态结算前，后继 $(e, s)$ 既不可启动执行，也不可提前落定为已撤销终态 |
| **第 2 层：守恒量输运因果** | `handoff_ver`、`permit_sent_seq`、`permit_recv_seq` | 分片所有权与并发执行配额在节点间转移时的质量守恒与去重 | `StrictOwnershipConservationInv`、`StrictPermitConservationInv`、`DownstreamBoundInv` |
| **第 3 层：通信回波与屏障因果** | `*_sync = 2`、`probe_sent`、`LocalPermitTurn`、`rx_permit_turn`、`last_permit_turn` | 纯本地往返确认、非单调需求轮次定界与代际持久轮次去重、整桶回收前置传播闭合 | `PermitTurnDedupInv`、`NoZombieResurrectionInv`、`EventualSettlement`、`EventualBucketGC` |
| **第 4 层：代际围栏终态仲裁** | `sink_gen`、`sink_fenced`、条件原子转移 $`\text{Pending} \to \{\text{Executed}, \text{Cancelled}\}`$ | 到期执行与撤销并发撞线、在途准入互斥以及崩溃超时接管重派发下的唯一终态裁决 | `SinkActivePendingInv`、`MonotoneSinkLatticeInv`（含 `MonotoneSinkExactlyOnceInv`） |

### 关键细节：撤销意图记录与撤销终态结算的因果解耦

在第 1 层实体因果链 $(e, 1) \to (e, 2)$ 中，若后继任务 $(e, 2)$ 在前驱 $(e, 1)$ 尚未结算时收到客户端撤销请求：
- **队列层墓碑写入是非阻塞的**：副本立即记录 $`\text{tombstones}[r] \leftarrow \text{tombstones}[r] \cup \{m_2\}`$ 并异步同步 `TOMB`，确保撤销意图不丢失；
- **汇点层终态落定受前驱屏障约束（`EnableCancelBarrier`）**：无论是活跃所有者执行 `SuppressCancelled` 还是副本在桶到期后推进 `Sink` 状态，均必须等待前驱 $(e, 1)$ 先完成终态结算（$`\text{known\_seq}[i][e] \ge s - 1 \land \text{sink\_seq}[e] \ge s - 1`$），否则会出现「后继 $(e, 2)$ 先一步在下游落定终态并推进 `sink_seq = 2`、前驱 $(e, 1)$ 仍在途未决」的因果倒置（由负对照 [CausalQueueField_Neg_NoCancelBarrier.cfg](../../formal/CausalQueueField_Neg_NoCancelBarrier.cfg) 直接复现）。

### 跨层混用反例：带外外部通道（Out-of-Band Channel Counterexample）

**不得将「第 3 层节点间内部同步顺序」当作「第 1 层跨请求因果顺序」依赖。**

- **反例构造**：
  设客户端向节点 $A$ 提交变更 $m_1$ 并收到成功响应后，立即经由客户端本地逻辑或外部服务 RPC 向节点 $B$ 提交依赖 $m_1$ 结果的后继变更 $m_2$。此时 $m_1 \to m_2$ 的真实因果链经由**系统外部通道**传递，而节点 $A \to B$ 的内部同步报文可能因网络抖动尚未到达节点 $B$。若接入方将 $m_1$ 与 $m_2$ 错误分配到两个独立的实体标识 $e_1 \neq e_2$，节点 $B$ 会在不知晓 $m_1$ 尚未结算的情况下直接执行 $m_2$。
- **工程修正规则**：
  凡跨越系统边界（经由客户端、外部网关或跨服务调用）串联的先后依赖，必须在第 1 层显式归入同一 `entity_id` 并赋予递增 `seq`（或显式携带前驱结算凭据），由 `CausalReadyLocal` 与下游 `sink_seq` 屏障确定性拦截等待。

---

## 四、统一状态演化视角与未验证扩展设想

### 1. 增量传播与追赶同步的代数同构及其边界

在已验证的队列墓碑、结算集合与因果游标子层中，节点状态由「已封口桶水位 `gc_watermark` + 实体结算游标向量 `known_seq` + 活跃桶单调集合」构成，使常规增量报文（`TOMB`、`SETTLE`）与重连追赶报文（`REJOIN_SYNC`）共享同一套幂等合并规则。

同时必须如实界定其边界：**分片活跃所有权（`owns`）与代际并发配额（`local_permit`）在故障接管时并非无协调并半格**，而是依赖 `TimeoutFencePeer` 在线性一致 `Sink` 上推进 `sink_gen` 剥夺被围栏节点的旧代执行权，随后被围栏节点通过 `Sink` 围栏拒绝响应或副本对端 `REJOIN_SYNC` 收敛至 `fenced_self = TRUE` 并清零旧代所有权与配额。

### 2. 未验证的理论扩展探讨（Unverified Explorations）

> **边界声明**：以下两项推演属于面向其他状态形态的代数结构探讨，**本仓库尚未编写对应的 TLA+ 规约或工程实现**，不作为已验证能力宣称。

1. **封口不相交区间上的结合统计半环归约**：
   对携带采样时间戳 $t$ 的有限数值采样流 $`(\text{source\_id}, \text{bucket\_id}, \text{seq}, t, x)`$，若在活跃桶 `L0` 内先按唯一幂等键 $`(\text{source\_id}, \text{seq})`$ 完成集合幂等去重并闭合封口水位，使各已封口时间桶的有限样本集两两不相交（$`A \cap B = \emptyset`$），并令直接桶内归约与摘要合并算子 $\oplus$ 统一采用确定性字典序全序键 $`k = (t, \text{source\_id}, \text{seq})`$ 决胜首尾样本（在时间戳 $t$ 相等时消除并列歧义，保证首尾选取满足严格结合律），则桶内明细可沿结合半环映射为定长统计元组 $\Sigma = (n, \sum x, \sum x^2, \min x, \max x, k_{\text{first}}, x_{\text{first}}, k_{\text{last}}, x_{\text{last}})$（其中 $`k_{\text{first}} = (t_{\text{first}}, \text{source\_id}_{\text{first}}, \text{seq}_{\text{first}})`$，$`k_{\text{last}}`$ 同理）及可选的超阈值离群样本列表。由于有限集合元组中包含严格正权重的样本计数分量 $n = |A| < \infty$（每条样本权重为 $1 > 0$；对单独的有限非负加性测度 $0 \le \mu(A), \mu(B) < \infty$ 则精确可加充要条件为 $\mu(A \cap B) = 0$），$`\Sigma(A \cup B) = \Sigma(A) \oplus \Sigma(B)`$ 逐分量精确成立当且仅当 $A \cap B = \emptyset$，可用于多级时间窗口预聚合；反之，在未完成去重封口前（$`A \cap B \neq \emptyset`$），计数分量 $n$（以及 $x \neq 0$ 时的 $\sum x, \sum x^2$）不具备幂等性，不可提前合并。
2. **显式暴露待定态的窗口确定性决胜**：
   对于允许在窗口期内向调用方返回「意向已受理、待窗口闭合裁决（Pending Finality）」的竞争型状态机，可在窗口经存活法定集合封口后，对同一封口意向集应用纯函数确定性排序规则选出唯一胜出项。该模式遵循 CAP / FLP 约束——它通过显式放弃「网络分区期间立即向两侧承诺不可撤销终局」的能力，换取受理阶段的本地无锁写入。

---

## 五、不适用边界（硬反例）与领域无关接入契约

### 1. 五类硬性不适用场景

1. **分区期内不可撤销的瞬时外部物理副作用或跨无关实体全局严格全序**：
   若外部副作用一旦触发即不可回滚且要求在网络孤岛下零等待放行，或系统要求任意两个无关实体事件之间具备微秒级全局严格全序，则违背公理二的跨实体可交换前提与分区守恒约束，必须采用单主定序器或同步共识日志。
2. **长尾慢节点阻塞整桶封口水位的权衡约束**：
   若等待全部初始副本无条件回执才推进 `gc_watermark`，单台失联节点即可拖住活跃窗口导致存储持续增长；因此协议必须绑定超时围栏剔除（`TimeoutFencePeer`）与重连自围栏追赶（`REJOIN_SYNC`），并严格遵守基底 3 的「副本作用域结算确认」与基底 4 的「围栏报文携带 `known_seq` 游标」，缺一不可。
3. **信息论上无定长精确合并摘要的基数统计与任意多关系关联**：
   精确去重基数（如 `COUNT(DISTINCT elem_id)`）或任意精确分位数在信息论上不存在亚线性定长精确合并摘要（除非退化为有界误差近似 Sketch 或保留全量明细）；未按 `entity_id` 对齐的即席多表关联查询同样不在本模型适用范围内。
4. **高频非单调多字段原地随机覆写**：
   对同一记录的大量非单调属性执行高频随机覆写的常规记录维护场景，强行拆解为半格或事件流会引入时钟偏斜冲突与元数据膨胀，直接使用成熟的关系型事务存储更为简洁可靠。
5. **单一热点 `entity_id` 的串行因果吞吐上限**：
   同一 `entity_id` 内严格执行 `seq - 1` 终态结算后才放行 `seq`。若单次下游 `Sink` 执行延迟为 $L_{\text{sink}}$，单个 `entity_id` 的理论吞吐上限被严格限制在 $1 / L_{\text{sink}}$（例如 $L_{\text{sink}} = 5\text{ ms}$ 时单实体上限为 $200\text{ ops/s}$）。高吞吐聚合热点必须在建模层拆分为 $K$ 个独立子实体键（Sub-Entity Sharding）。

### 2. 领域无关接入契约与抽象状态流转示意

上层状态机接入本协议时，仅需声明三项领域无关契约：

1. **最小因果闭合键 `entity_id` 与前驱闭合的连续单调序号 `seq`**：仅当两个操作存在严格先后依赖时才共享同一 `entity_id`；严禁将全局所有任务填入同一常量键，亦严禁把存在带外先后依赖的操作拆入不同 `entity_id`。同一 `entity_id` 的序号须满足前驱闭合（形式化规约以 `ASSUME` 显式约束从初始游标 `0` 起按 `1, 2, ...` 连续递增、无跳号缺口，即 `seq > 1` 必存在同实体前驱 `seq - 1`；若工程上经历快照截断，则须先在下游 `Sink` 与各副本持久化初始化基线游标 `base_seq[e]` 后再准入 `base_seq[e] + 1`）。
2. **源端生成且重试不变的操作标识 `msg_id / req_id`**：幂等键必须在请求源头生成，并在全链路超时重传中保持恒定。
3. **线性一致下游汇点（`Sink`）的代际围栏与条件原子终态表**：下游执行端须校验接管代际围栏，并以条件原子更新（CAS）维护每条任务的互斥吸收终态。

#### 抽象状态流转示意：有界配额预留 + 主因果链与独立可撤销延迟任务协同

设某分布式资源控制系统需同时满足「总额度不超发」「主状态链低延迟推进」「超时未完结自动触发回收任务」与「整点集中到期不击穿下游并发上限 $C_{\max}$」：

1. **本地配额预留（配额守恒场）**：调用方携带源端 `req_id` 在就近节点原子预留 $1$ 单位本地可用额度；若后续需与队列写入联动，入口节点通过本地原子 Outbox（或共享 WAL）保证配额预留与队列发布同生共死。
2. **主因果链与延迟定时器子键解耦发布（无主 $k=2$ 副本）**：
   - 主状态链使用 `entity_id = e`，向即时桶写入初始化任务 `(e, seq = 1, b = 0)`；
   - 延迟超时检查使用独立定时器子键 `entity_id = e#timer`，向目标到期桶写入可撤销延迟任务 `(e#timer, seq = 1, b = b_due)`。
   - *解耦原因*：若错误地将延迟任务编码为主链上的 `(e, seq = 2, b = b_due)`，则受桶到期条件 $`b_{\text{due}} \le \text{mature\_bucket}`$ 约束，即便该延迟任务提前写入了撤销墓碑，主链后续即时任务 `(e, seq = 3, b = 0)` 也会被迫阻塞至 $b_{\text{due}}$ 到期才能结算。拆分为 `e` 与 `e#timer` 并在下游汇点对实体 $e$ 的终态记录做原子条件转移，即可消除该阻塞。
3. **到期前正常完结（墓碑静默抑制）**：若实体 $e$ 在 $b_{\text{due}}$ 到期前已在主链推进 `(e, seq = 2, b = 0)` 转移至完结态 `Completed`，同时向 `e#timer` 的 $k$ 个副本写入撤销墓碑 `TOMB`。当桶 $b_{\text{due}}$ 成熟时，`e#timer` 的活跃所有者通过 `SuppressCancelled` 本地结清该定时任务，不消耗 $C_{\max}$ 并发配额、不触发下游副作用执行；桶内任务全部结清后整桶物理摘除并推进 `gc_watermark`。
4. **到期临界点并发竞态（线性一致汇点原子二选一）**：若主链推进与 `e#timer` 到期执行在 $b_{\text{due}}$ 成熟时刻并发抵达下游汇点，汇点在实体状态记录上执行带代际围栏的条件原子转移 `Pending -> Completed` 或 `Pending -> Expired`：
   - 若 `Completed` 先成功跃迁：`e#timer` 的到期执行命中吸收终态后幂等空转返回；
   - 若 `Expired` 先成功跃迁：迟到的主链完结请求被明确拒绝，并按需签发带唯一凭据的单次额度释放指令归还预留配额。
5. **集中到期流量削峰（$`C_{\max}`$ 并发配额守恒场）**：即便同一时间桶 $b_{\text{due}}$ 内有大量未撤销延迟任务同时成熟，全集群同一时刻进入下游汇点处于活跃执行态的请求总数仍受守恒配额硬约束（$`|\text{sink\_active}| \le C_{\max}`$），按配额周转速率平滑排空。
