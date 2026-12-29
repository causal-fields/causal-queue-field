[English](../../THEORY.md) | **简体中文**

# 因果场与有控代数归约理论说明（Causal Fields & Controlled Algebraic Reduction）

本文梳理支撑资源配额守恒场与因果队列及延迟调度场的底层代数结构、四层正交因果边界、模型前提与不适用场景。所有已验证结论均严格限定在对应模型参数边界内；未验证扩展均单独标注。

- **第 1 级（代数推导）**：本文给出的固定视界投影 $\pi_W$ 与代数归约充要条件（未做模型检验）。
- **第 2 级（有界形式化穷举验证）**：官方 `SANY2` + `TLC2`（$`N=3, k=2, f=1`$、$\text{gen} \in \{0,1\}$、`Cardinality(CrashableNodes) <= 1`、纯 `WF_vars`、零 `CONSTRAINT`），10 个正向切片（`10,338,184` 生成 / `2,255,376` 去重）+ 9 个单开关负对照。
- **第 3 级（有界深度随机抽样）**：3 组 `TLC2 -simulate` 配置，共 `75,000` 条轨迹 / `10,779,795` 状态（`depth <= 100`，零违例；不宣称每条轨迹抵达终态静默）。
- **第 4 级（配套运行原型）**：[causal-fields/field-engine](https://github.com/causal-fields/field-engine)（C++20 运行原型，**本 TLA+ 模型与该实现之间没有机器检验的精化证明**）与 [causal-fields/conservation-field](https://github.com/causal-fields/conservation-field)（独立配额场子系统，跨系统衔接需本地原子 Outbox 或共享 WAL）。
- **未验证扩展**：`Keyed ConsumedSet` 封口标量化、不相交区间统计半环归约与窗口待定终局决胜函数（第二节基底 4、第四节第 2 小节）尚未编写 TLA+ 规约或工程代码。完整 23 项 `TLC2` 矩阵与模型–原型具体差异见 [AXIOMS.md](./AXIOMS.md) 第三节第 2 小节与第四节。

---

## 一、问题背景：过早标量化导致的信息丢失

在存在重试与故障切换的异步网络中，「无锁并发」与「精确一致」的冲突主要源于在活跃并发窗口内**过早将离散事件压缩为无身份标量（例如直接原地覆盖 `count <- count + 1`）**。将两次请求直接覆盖为 `2` 会不可逆地丢失两类信息：

1. **操作者身份**：究竟是哪两个源端请求标识（$`\text{req\_id}_a, \text{req\_id}_b`$）产生了更新；
2. **位置与因果坐标**：变更发生的节点 $i$、实体因果坐标 $(e, s)$ 与离散到期时间桶 $b$。

坐标丢失后，节点收到超时重传请求时无法区分「已计入 `2` 的历史重放」与「全新请求」，只能退回写入热路径的单主串行化或跨节点互斥锁。本协议遵循两阶段原则：

```math
\text{活跃窗口保留身份与坐标（无锁单调传播与守恒流转）} \;\xrightarrow{\;\text{本地因果切面封口与闭合}\;}\; \text{按代数前提归约并回收历史明细}
```

- **封口前保留坐标**：在重传、流转与延迟等待尚未收敛时保留请求标识、实体序号、累计有向边通量与桶号，使热路径免于跨实体全局锁。
- **封口后有控归约**：当时间桶确认封口写入、本地副本全量结清且收到活跃对端传播确认后，立即物理删除载荷与墓碑并压缩为单节点 $O(1)$ 的 `gc_watermark[i]`，同时保留 $O(|E_{\text{active}}|)$ 活跃实体游标 `known_seq[i][e]` 以支持跨桶因果校验（基底 4）。

---

## 二、四条代数与协议构造基底

### 基底 1：单调并半格与线性一致互斥终态仲裁的严格区分

1. **队列层单调并半格 $(S, \sqcup)$**：满足交换律（$x \sqcup y = y \sqcup x$）、结合律（$`(x \sqcup y) \sqcup z = x \sqcup (y \sqcup z)`$）与幂等律（$x \sqcup x = x$），无需中心锁即可单调收敛：
   - 撤销意图墓碑集：$`\text{tombstones}[i] \leftarrow \text{tombstones}[i] \cup \{m\}`$（仅记录意图，不等同于终态仲裁）；
   - 本地已结算集：$`\text{settled\_msgs}[i] \leftarrow \text{settled\_msgs}[i] \cup \{m\}`$；
   - 实体已知结算游标：$`\text{known\_seq}[i][e] \leftarrow \max(\text{known\_seq}[i][e], s)`$。

   节点临时离线、丢包或网络分区只影响本地可观测视图：单调吸收（$\sqcup$）与累计有向边通量保持全局不变式，并在连通恢复后自愈，不依赖写法定人数或提前核销在途状态。
2. **线性一致 `Sink` 上的互斥终态仲裁（非并半格）**：单任务汇点状态空间为 $`\{\text{Pending}, \text{Executed}, \text{Cancelled}\}`$，满足 $\text{Pending} \prec \text{Executed}$ 与 $\text{Pending} \prec \text{Cancelled}$，但**$`\text{Executed}`$ 与 $\text{Cancelled}$ 为不可比较的互斥吸收终态，不存在最小上界 $\text{Executed} \sqcup \text{Cancelled}$**。当到期执行与撤销或接管重派发竞态时，无协调并半格无法在分区两侧独立裁定唯一终态，协议架构上显式依赖**共享线性一致 `Sink`** 执行代际围栏条件原子转移（CAS）：
   - **执行准入（`StartExec`）**：校验调用方围栏（$`\text{node\_gen}[i] = \text{sink\_gen} \land i \neq \text{sink\_fenced}`$）、前驱屏障、$`\text{sink\_state}[m] = \text{Pending}`$ 且 `sink_active` 无同消息在途执行后，才准入令牌并递增 `node_inflight`（若已处终态则不改 `sink_active`/`node_inflight`，直接返回 `sink_seq[e]`）。
   - **执行完成（`FinishExec`）**：要求持有匹配活跃令牌 $`\text{req} \in \text{sink\_active}`$、有效令牌围栏且 $`\text{sink\_state}[m] = \text{Pending}`$，原子跃迁至 $\text{Executed}$（$1$ 次副作用，推进 `sink_seq[e]`）并移除令牌。
   - **撤销结算（`SuppressCancelled` / `IssueCancel`）**：要求桶已成熟（$`\text{MsgBucket}(m) \le \text{mature\_bucket}`$）、围栏有效、$`\text{sink\_state}[m] = \text{Pending}`$、无同消息 `sink_active` 且前驱已结清（$`\text{sink\_seq}[e] \ge \text{MsgSeq}(m) - 1`$），原子跃迁至 $\text{Cancelled}$ 并推进 `sink_seq[e]`。
   - **吸收不动点**：一旦进入 $\text{Executed}$ 或 $\text{Cancelled}$，迟到重放既不重入 `sink_active` 也不产生额外副作用（`sink_effect_count[m] <= 1`）。

#### 固定视界投影 $\pi_W$（第 1 级，非精化定理）

将持久态表示为三坐标直积 $X = (B, H, E)$：按桶作用域的不可变步骤事实与撤销（$B$）、合并见证（$H$）与实体进度（$E$）。按键以集合并或确定性最大值（含决胜序）合并，单调游标各分量独立合并。对共同固定视界 $W$，$\pi_W$ 丢弃 $B, H$ 中 $b \le W$ 的键并对 $E$ 取恒等映射，满足精确并同态 $\pi_W(X \sqcup Y) = \pi_W(X) \sqcup \pi_W(Y)$（每个键在两侧要么一同丢弃，要么执行相同并运算）。该律仅适用于持久事实，不适用于执行资格、在途配额归属或互斥汇点终局，且须满足三条前提：

1. 将 `(entity_id, seq)` 在全部版本与撤销上绑定至唯一不可变 `due_bucket`（否则被丢弃版本可能在投影前挤掉保留胜者）。
2. 按 `(entity_id, coalescing_key, witness_due_bucket)` 维护最大值，严禁跨桶只留单一最大值，也严禁在并运算期间破坏性地将任务改写为墓碑。读时 **L1** 阻塞同序号旧候选直至胜出载荷到达；**L2** 由不同序号上严格更高的同键活跃见证推导被取代；**L3** 允许显式取代记录凭该见证或封口后结算。按 `(coalesce_version, task_id)` 字典序比较，确保剪枝任一见证不抹除其他桶的证据。
3. 实体游标相对整桶 GC 视界为 $+\infty$。状态场退役须同时满足显式关闭、TTL 已过、无未决工作且 `settled_seq >= known_seq`，仅空闲不足以退役。若无墓碑退役遇到同一实体标识可被任意迟到重放复用，则无法区分已遗忘实体与从未见过的实体；因此安全遗忘须依托显式的不复用/新分叉契约（已关闭实体分叉永不复用；同一逻辑实体的新工作开启新的分叉/实体代际），并配合本地视界/代际对迟到重放包的拒绝，无需全局协调，也不保留无界墓碑。

### 基底 2：携带坐标的守恒律与时钟假设边界

总量受限资源不采用无坐标共享计数器，而在显式坐标上维护离散守恒关系：

- **空间有向边单调通量守恒**（关联仓库 `causal-fields/conservation-field`）：节点 $i$ 的本地可用配额由初始份额 $Q_i^0$、本地已提交扣减 $c_i$ 与有向边单调累计通量决定：

  $`\displaystyle a_i = Q_i^0 - c_i + \sum_{k \neq i} \text{recv}_{i \leftarrow k} - \sum_{j \neq i} \text{sent}_{i \to j}, \quad 0 \le \text{recv}_{j \leftarrow i} \le \text{sent}_{i \to j}`$

  在途报文对应非负通量 $`\text{sent}_{i \to j} - \text{recv}_{j \leftarrow i} \ge 0`$，丢包仅暂时冻结在途份额而不凭空膨胀总量。
- **质量为 $1$ 的分片所有权守恒**（本仓库场 A，`StrictOwnershipConservationInv`）：在未围栏活跃纪元节点集 $V_{\text{live}}$ 上，每条未决消息满足：

  $`\displaystyle \text{LiveOwnerMass}(m) + \text{LiveHandoffMass}(m) \le 1`$

  （$\text{Pending}$ 且 $V_{\text{live}}$ 收敛至当前 `sink_gen` 时恰好为 $1$），配合 `+2` 积压迟滞（`ActiveOwnedCount(i) >= obs_owned[i][j] + 2`，v0.1 为单跳 `handoff_ver` $\in \{0,1\}$）。
- **代际下游并发配额精确守恒**（本仓库场 B，`StrictPermitConservationInv`）：在有效代际节点集 $V_{\text{valid}}$ 上：

  $`\displaystyle \text{IdleGenPermitSum} + \text{InFlightGenPermitSum} + |\text{sink\_active}| = C_{\max}`$

  该式在已检验切片内约束活跃执行上限（非无界容错宣称）。
- **时钟依赖的诚实区分**：上述三条守恒律**完全不依赖物理墙钟同步**；但**公理四的延迟时间桶成熟（$`b \ge 1`$）在工程上依赖粗粒度物理时钟**，要求跨节点时钟偏斜严格小于封口安全裕度（$|\Delta t_{\text{skew}}| < \Delta_{\text{seal}}$）。

### 基底 3：本地可验证的副本作用域因果切面闭合

节点 $i$ 仅在本地同时验证以下三项条件闭合时，才将 `gc_watermark[i]` 从 $b - 1$ 推进至 $b$：

1. **桶写入封口**：$`b \le \text{mature\_bucket} \land \text{gc\_watermark}[i] = b - 1`$；
2. **本地副本全量结清**：桶 $b$ 无在途移交或执行，本地桶 $b$ 全部 `durable_chunks[i]` 已入 `settled_msgs[i]` 且释放 `owns[i][m]`；
3. **活跃对端传播屏障闭合**：桶 $b$ 所有 `SETTLE`/`TOMB` 同步已获未围栏目标对端回执（或节点 $i$ 自身已围栏且无活跃执行并收齐副本结清回执）。

**副本作用域水位安全约束（`UnsettledReplicaDurabilityInv`）**：在 $k < N$ 下，`gc_watermark[src] >= b` 仅证明 `src` 自身持有的副本已结清，绝不代表非副本分片 $m' \notin R^{-1}(\text{src})$ 已结清。追赶节点处理 `REJOIN_SYNC` 时，仅在 $m \in \text{pkt.settled}$ 或 $\text{src} \in R(m) \land \text{MsgBucket}(m) \le \text{pkt.wm}$ 时才标记 $m$ 已结清。

### 基底 4：封口后的有控归约及其充要前提

1. **因果队列场的「桶水位 + 活跃实体游标」归约（已形式化验证）**：
   - *桶历史维度（单节点 $O(1)$）*：桶 $b$ 闭合后物理删除载荷、墓碑与逐消息同步槽位并压缩为 `gc_watermark[i] = b`。来自已围栏发端的 `HANDOFF`/`TOMB`/`SETTLE` 直接回传 `REJOIN_SYNC` 且不改本地状态；来自未围栏发端且 $`\text{MsgBucket}(m) \le \text{gc\_watermark}[\text{dst}]`$ 时，`HANDOFF`/`TOMB` 直接回执而不回写已回收桶，`SETTLE` 仅清理匹配 `pending_handoff`、按 $\max$ 合并 `known_seq` 并回执（`NoZombieResurrectionInv`）。
   - *跨桶实体因果维度（$`O(|E_{\text{active}}|)`$）*：活跃实体游标 `known_seq[i][e]` 跨越整桶 GC 保留，并在 `FENCE`/`FENCE_ACK`/`REJOIN_SYNC` 中按分量取 $\max$ 合并（相对整桶 GC 视界为 $+\infty$，退役条件见 [AXIOMS.md](./AXIOMS.md) 第四节）。
2. **加性测度与统计半环归约的有限测度零交集/不相交充要条件（未验证扩展）**：
   对一般有限非负加性测度（$0 \le \mu(X), \mu(Y) < \infty$），精确加性 $\mu(X \cup Y) = \mu(X) + \mu(Y)$ 成立**当且仅当交集测度为零（$\mu(X \cap Y) = 0$）**。当离散元素均带严格正权重（如请求基数 $|X|$ 权重为 $1 > 0$）时，退化为严格不相交 $X \cap Y = \emptyset$。因此对键控已消费请求集（`Keyed ConsumedSet`，未编写 TLA+ 规约）做封口标量化须满足两项硬前提：
   - (a) *跨节点重试归属与显式释放凭据*：同一 `req_id` 超时重试到不同节点 $A, B$ 可能各自预留 $1$ 份额度；单纯集合并 $S_A \cup S_B$ 仅能事后发现重复，无法自动退回多余预留，必须引入确定性胜出归属规则（如最小 `(timestamp, node_id)`）并签发绑定唯一凭据的单次释放记录；
   - (b) *全节点写封口前提*：压缩窗口 $w$ 的请求去重表前，须确认全部 $N$ 个持配额节点（或围栏闭合后的全部存活成员）均已封口窗口 $w$ 且越过客户端最大重试周期。

---

## 三、「因果性」的四层正交拆分与跨层反例

| 层级 | 状态载体 | 职责边界 | 对应形式化性质 |
|---|---|---|---|
| **第 1 层：实体内因果偏序** | $`(\text{entity\_id}, \text{seq})`$、`known_seq`、`sink_seq` | 同一实体内的严格状态演进次序；不同实体之间完全并发可交换 | `CausalOrderInv`：前驱 $(e, s-1)$ 未达终态前，后继 $(e, s)$ 既不可启动执行亦不可提前落定撤销终态 |
| **第 2 层：守恒量传输因果** | `handoff_ver`、`permit_sent_seq`、`permit_recv_seq` | 分片所有权与并发执行配额在节点间流转的质量守恒与去重 | `StrictOwnershipConservationInv`、`StrictPermitConservationInv`、`DownstreamBoundInv` |
| **第 3 层：通信回波与屏障因果** | `*_sync = 2`、`probe_sent`、`LocalPermitTurn`、`rx_permit_turn`、`last_permit_turn` | 纯本地往收回执、非单调需求轮次定界与代际持久轮次去重，以及整桶物理回收的传播闭合前提 | `PermitTurnDedupInv`、`NoZombieResurrectionInv`、`EventualSettlement`、`EventualBucketGC` |
| **第 4 层：代际围栏终态仲裁** | `sink_gen`、`sink_fenced`、条件原子转移 $`\text{Pending} \to \{\text{Executed}, \text{Cancelled}\}`$ | 到期执行与撤销碰撞、在途准入互斥以及崩溃/超时接管重派发下的唯一终局裁定 | `SinkActivePendingInv`、`MonotoneSinkLatticeInv`（含 `MonotoneSinkExactlyOnceInv`） |

固定视界投影 $\pi_W$ 保留第 1 层游标，但不能授权第 2 层转移、确立第 3 层送达或裁定第 4 层终局。涉及跨层的配额让渡迟滞、冷启观察者恢复及原型传输/合并边界详见 [AXIOMS.md](./AXIOMS.md) 第二节与第四节。

### 关键细节：撤销意图记录与撤销终态结算的因果解耦

在实体因果链 $(e, 1) \to (e, 2)$ 中，若前驱 $(e, 1)$ 尚未结算而后继 $(e, 2)$ 收到撤销请求：队列层墓碑落盘（`tombstones[r] <- tombstones[r] U {m_2}`）是非阻塞的，而汇点层 `Cancelled` 终态结算（`SuppressCancelled`/`IssueCancel`）必须等待前驱 $(e, 1)$ 先结清（`EnableCancelBarrier`；否则出现后继提前推进 `sink_seq = 2` 而前驱仍在途的因果倒置，由 [CausalQueueField_Neg_NoCancelBarrier.cfg](../../formal/CausalQueueField_Neg_NoCancelBarrier.cfg) 直接复现）。

### 跨层误用反例：带外通道（Out-of-Band Channel）反例

**严禁把「第 3 层节点间内部同步顺序」当作「第 1 层跨请求因果顺序」。** 若客户端向节点 $A$ 提交 $m_1$ 并在收到成功响应后经外部通道立即向节点 $B$ 提交依赖 $m_1$ 的 $m_2$，此时 $A \to B$ 内部同步可能因抖动尚未到达；若接入方误将 $m_1$ 与 $m_2$ 分配至不同 `entity_id`（$e_1 \neq e_2$），节点 $B$ 会直接执行 $m_2$。凡经系统外部串联的先后依赖，必须在第 1 层归入同一 `entity_id` 并递增 `seq`（或显式携带前驱结算凭据），由 `CausalReadyLocal` 与 `sink_seq` 确定性拦截等待。

---

## 四、状态演进统一视角与未验证扩展探讨

### 1. 增量传播与追赶同步的代数同构及其边界

在已验证的墓碑、结算集与因果游标子层中，节点状态由「已封口 `gc_watermark` + `known_seq` 向量 + 活跃桶单调集合」构成，因此日常增量（`TOMB`、`SETTLE`）与重连追赶（`REJOIN_SYNC`）共享同一套幂等合并规则。反之，**活跃分片所有权（`owns`）与代际配额（`local_permit`）在故障接管下不是无协调并半格**：由 `TimeoutFencePeer` 在线性一致 `Sink` 推进 `sink_gen` 吊销旧代执行权，被围栏节点再通过汇点拒绝或 `REJOIN_SYNC` 收敛至 `fenced_self = TRUE` 并清零旧代所有权与配额。

### 2. 未验证的理论扩展探讨（Unverified Explorations）

> **边界声明**：以下两项讨论面向其他状态形态，**本仓库尚未编写任何对应 TLA+ 规约或工程代码**，不宣称为已验证能力。

1. **封口不相交区间的结合性统计半环归约**：对有限数值样本流 $`(\text{source\_id}, \text{bucket\_id}, \text{seq}, t, x)`$，在活跃桶内按唯一幂等键 $`(\text{source\_id}, \text{seq})`$ 去重并封口确保有限集合两两不相交（$A \cap B = \emptyset$），且桶内归约与合并 $\oplus$ 统一以字典序全序键 $`k = (t, \text{source\_id}, \text{seq})`$ 裁定首尾样本后，可映射为定长统计元组 $\Sigma = (n, \sum x, \sum x^2, \min x, \max x, k_{\text{first}}, x_{\text{first}}, k_{\text{last}}, x_{\text{last}})$（加可选越界样本列表）。因计数分量 $n = |A| < \infty$ 具严格正单位权重（对一般有限非负测度 $\mu$，精确加性当且仅当 $\mu(A \cap B) = 0$），$\Sigma(A \cup B) = \Sigma(A) \oplus \Sigma(B)$ 逐分量成立当且仅当 $A \cap B = \emptyset$；去重封口完成前，$n$（及 $x \neq 0$ 时的 $\sum x, \sum x^2$）不具幂等性，禁止提前合并。
2. **显式暴露待定态（Pending Finality）的窗口确定性决胜**：对允许在窗口期内向调用方返回「意图已受理、窗口封口后裁定」的竞争状态机，可在活跃多数派封口窗口后对同一封口意图集施加纯函数确定性排序选出唯一胜者——遵循 CAP/FLP，以放弃分区内即时不可撤终局换取受理阶段本地无锁写入。

---

## 五、不适用边界（硬反例）与领域无关接入契约

### 1. 物理与工程边界

1. **分区内即时不可撤外部物理副作用或跨无关实体全局严格全序**：违背公理二跨实体可交换前提与分区守恒约束，须使用单主定序器或同步共识日志。
2. **慢节点阻塞连续回收水位的权衡**：等待全体未围栏成员的连续 GC 前沿在慢节点出现时会使回收停顿、留存空间增长，但不构成写入门禁；超时围栏可解除该依赖，剩余成员仍须闭合前缀。
3. **信息论上无定长精确可合并摘要的基数统计与任意多表关联**：精确去重计数（如 `COUNT(DISTINCT elem_id)`）、精确任意分位数及非 `entity_id` 对齐的即席多表关联超出本模型范围。
4. **高频非单调多字段原地随机覆写**：常规记录多属性原地随机更新更适合直接使用成熟关系事务存储，强拆并半格只会引入时钟偏斜冲突与元数据膨胀。
5. **单个热点 `entity_id` 的串行吞吐上限**：同 `entity_id` 严格串行等待前驱结算，理论上限为 $1 / L_{\text{sink}}$（如 $L_{\text{sink}} = 5\text{ ms}$ 时上限 $200\text{ ops/s}$），热点须在建模层拆分为 $K$ 个独立子实体键（Sub-Entity Sharding）。
6. **传播前持久性与形式化范围边界**：存储层无跨副本写 Quorum（传播前唯一副本连同节点丢失为明确物理边界）。形式化验证前提为汇点线性一致、实体序号连续闭合、封口时钟偏差有界、信道与故障预算有限及弱公平；汇点空间开销（每保留桶围栏 $O(1)$ + 未退役实体游标 $O(|E_{\text{active}}|)$）及模型–原型具体差异见 [AXIOMS.md](./AXIOMS.md) 第四节。有界 `TLC2` 检查仅覆盖有限配置切片：形式化模型只有单次全局代际切换（$\text{gen} \in \{0,1\}$）与单一故障候选；弱公平作用于整体推进动作，在持续补充的异构需求下不能为每个申请方限定等待时间；`PermitSurplusHysteresis` 切片中工作量量子与余量让渡分支重叠，而 `Healthy` 切片含可手推的纯余量路径但未记录可达见证；不同检查之间状态统计一致仅表示统计数值一致，不等同于状态图同构、逐边等价或精化证明。

### 2. 领域无关接入契约与抽象状态流转示意

上层状态机接入仅需声明三项领域无关契约：

1. **最小因果闭合键 `entity_id` 与前驱闭合连续序号 `seq`**：仅存在严格先后依赖时共享同一 `entity_id`（严禁全局共用常量键或将带外依赖拆入不同键）。序号从 `0` 起按 `1, 2, ...` 连续递增（快照截断后须先在汇点与副本持久初始化 `base_seq[e]` 再准入 `base_seq[e] + 1`）。
2. **源端生成且重试不变的幂等键 `msg_id / req_id`**：在请求源头生成并在全链路超时重传中保持恒定。
3. **线性一致下游 `Sink` 的代际围栏与条件原子终态表（CAS）**：校验接管代际围栏并按任务维护互斥吸收终态。

#### 抽象状态流转示意：有界配额预留 + 主因果链与独立可撤销延迟任务协同

1. **本地配额预留（配额守恒场）**：携带源端 `req_id` 本地原子预留 $1$ 单位额度；需联动队列写入时通过本地原子 Outbox（或共享 WAL）保证同生共死。
2. **主因果链与延迟定时器子键解耦发布（无主 $k=2$ 副本）**：主链以 `entity_id = e` 写入 `(e, seq = 1, b = 0)`，超时检查以独立子键 `entity_id = e#timer` 写入 `(e#timer, seq = 1, b = b_due)`。*解耦原因*：若把延迟任务塞进主链 `(e, seq = 2, b = b_due)`，即便提前写墓碑，主链后续即时任务 `(e, seq = 3, b = 0)` 也会受 $b_{\text{due}} \le \text{mature\_bucket}$ 阻塞直至到期。
3. **到期前正常完结（墓碑静默抑制）**：若 `(e, seq = 2, b = 0)` 在 $b_{\text{due}}$ 到期前将 $e$ 推至 `Completed`，同时向 `e#timer` 的 $k$ 副本写 `TOMB`。到期时由 `SuppressCancelled` 本地结清，零配额消耗、零下游副作用，随后整桶 GC。
4. **到期临界点并发竞态（线性一致 `Sink` CAS）**：若主链完结与 `e#timer` 到期执行碰撞，汇点原子择一跃迁 `Pending -> Completed` 或 `Pending -> Expired`：胜出者使另一方幂等空转（若 `Expired` 胜出则按需签发带唯一凭据的额度释放指令）。
5. **集中到期流量削峰（$`C_{\max}`$ 配额守恒场）**：$b_{\text{due}}$ 内大量未撤销延迟任务同时成熟时，全集群活跃执行数仍受 $`|\text{sink\_active}| \le C_{\max}`$ 硬约束，按配额周转速率平滑排空。
