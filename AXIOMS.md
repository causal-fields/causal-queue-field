# 因果队列与延迟调度场公理规约（Causal Queue & Delay Field Axioms v0.1）

本文档定义 **因果队列与延迟调度场（Causal Queue & Delay Field, v0.1）** 的形式化公理假设、协议状态转移约束、安全与活性不变式及工程适用边界。对应的协议级 TLA+ 规约见 [formal/CausalQueueField.tla](formal/CausalQueueField.tla)，官方 Java `SANY2` 与 `TLC2` 验证原始输出见 [results/tlc_verification.txt](results/tlc_verification.txt)，底层代数归约条件与跨层因果分析见 [THEORY.md](THEORY.md)。

---

## 一、设计背景与协议目标

在存在网络丢包、报文复制、乱序投递与节点崩溃的异步分布式环境中，兼顾「实体内因果顺序」「可撤销延迟调度」「历史元数据物理回收」与「下游并发容量保护」通常面临四项工程张力：

1. **写入路径的单主串行协调开销**：依赖分区单主分配全局连续偏移量时，主节点网络抖动或切换会引入选主停顿与写入尾延迟波动。
2. **无关实体共享全局全序造成的不必要耦合**：大多数状态机更新仅要求同一实体标识（`entity_id`）内部严格按因果序号推进，不同实体之间的操作彼此可交换；强制建立跨实体的全局全序会限制并发度。
3. **全局暂停式重平衡与集中到期流量冲击**：消费节点扩缩容或故障切换时的整组暂停重分配会引发吞吐抖动；同时，大量延迟任务在同一时间桶集中成熟时，若无集群级并发总量约束，容易超过下游执行端的最大承载上限 $C_{\max}$。
4. **乱序重传下的撤销墓碑累积与跨桶因果回收冲突**：若逐条维护细粒度时间索引与撤销记录，在允许网络迟到重传的前提下，历史去重元数据与墓碑集合容易随运行时间单调增长；而若粗暴按桶删除历史，又可能破坏跨时间桶的实体因果前驱校验或误删未决副本。

本仓库的形式化规约在不引入分区选主、全局暂停式重平衡或跨实体全局排序树的前提下，围绕四条正交协议公理构建有界模型并验证其安全与活性边界：

| 协议维度 | 形式化机制 | 核心不变式与边界 |
|---|---|---|
| 持久性与无主写入 | **公理一**：无主 $k$ 副本不可变落盘（$N=3, k=2, f=1$）与副本作用域追赶 | `UnsettledReplicaDurabilityInv`（容忍 $f = k - 1$ 节点故障，需满足刷盘先于发包假设） |
| 局部因果顺序 | **公理二**：单实体 $(\text{entity\_id}, \text{seq})$ 执行与撤销双路径前驱屏障 | `CausalOrderInv`（无关实体并发可交换，同实体前驱未结清前严禁后继执行或提前落定撤销终态） |
| 负载均衡、故障接管与并发反压 | **公理三**：双守恒场（质量为 $1$ 的分片所有权场 + 代际下游 $C_{\max}$ 并发配额场）+ 线性一致汇点代际围栏仲裁 | `StrictOwnershipConservationInv`、`StrictPermitConservationInv`、`DownstreamBoundInv`、`MonotoneSinkLatticeInv` |
| 可撤销延迟桶与历史物理回收 | **公理四**：队列层单调墓碑并半格 + 副本作用域整桶物理回收 + 跨桶实体游标保持 | `ZeroFaultCancelSuppressionInv`、`NoZombieResurrectionInv`（单节点 $O(1)$ 桶水位 + $O(|E_{\text{active}}|)$ 活跃实体游标） |

---

## 二、四条核心公理与形式化不变式

### 公理一：无主 $k$ 副本不可变落盘与副本作用域安全追赶

设集群节点集合为 $V$，$|V| = N$（模型取最小非平凡规模 $N = 3$）。每条不可变任务消息 $m$ 具有确定性副本集合 $R(m) \subseteq V$，$|R(m)| = k$（模型取 $k = 2$），并归属离散时间桶 $b = \text{MsgBucket}(m) \in \{0, \dots, B_{\max}\}$：

1. **无主多副本持久化前提**：消息发布不经过单主定序器，直接作为不可变载荷块写入 $R(m)$ 中 $k$ 个副本的本地持久存储 `durable_chunks[i]`，并指定初始活跃所有者 $\text{MsgInitOwner}(m) \in R(m)$。
   - *工程刷盘假设*：形式化模型中的 `durable_chunks[i]` 表示已完成持久化落盘的数据块（崩溃重启 `RebootNode` 后保留，仅易失内存态清空）；工程落地时必须保证本地日志完成 `fsync` 刷盘后，才向调用方确认发布或向对端发出协议报文。
2. **鸽笼原理持久性不变式（`UnsettledReplicaDurabilityInv`）**：在最多 $f = k - 1$（$N = 3, k = 2$ 时 $f = 1$）个节点发生永久停机或崩溃重启的任意可达状态下，对所有尚未在下游汇点结算的任务 $m$，恒有 $|R(m) \setminus F| \ge 1$：
   $$\forall m \in \text{Msgs} : \text{sink\_state}[m] = \text{Pending} \implies \exists i \in R(m) : \text{alive}[i] \land m \in \text{durable\_chunks}[i]$$
3. **副本作用域追赶约束**：在 $k < N$ 拓扑下，节点 $\text{src}$ 的桶回收水位 `gc_watermark[src]` 仅证明 $\text{src}$ 自身副本集内的分片已结清。被围栏或重启追赶的节点 $\text{dst}$ 在处理 `REJOIN_SYNC` 时，仅当 $m \in \text{pkt.settled}$ 或 $\text{src} \in R(m) \land \text{MsgBucket}(m) \le \text{pkt.wm}$ 时才将本地分片 $m$ 记入 `settled_msgs[dst]`，绝不凭非副本节点的桶水位直接物理删除本地未决 `durable_chunks[dst]`。

---

### 公理二：单实体因果偏序与双路径前驱结算屏障

每条消息携带实体因果坐标 $(e, s) = (\text{MsgEntity}(m), \text{MsgSeq}(m))$，定义实体内严格偏序：
$$m_1 \prec m_2 \iff \text{MsgEntity}(m_1) = \text{MsgEntity}(m_2) \land \text{MsgSeq}(m_1) < \text{MsgSeq}(m_2)$$

1. **跨实体可交换并发**：当 $\text{MsgEntity}(m_1) \neq \text{MsgEntity}(m_2)$ 时，两条消息在协议层无先后顺序约束，可在任意副本节点并发派发与结算。
2. **执行与撤销双路径前驱结算屏障（`CausalOrderInv`）**：
   同一实体 $e$ 的后继任务 $(e, s)$（$s > 1$）不仅在启动下游执行（`StartExec`）时受前驱结算屏障约束，在下游汇点落定已撤销终态（`SuppressCancelled`、`IssueCancel`）时同样受前驱屏障（`EnableCancelBarrier`）约束：
   - **队列层墓碑非阻塞记录**：客户端发出撤销请求时，副本节点立即单调并入 $\text{tombstones}[r] \leftarrow \text{tombstones}[r] \cup \{m\}$ 并异步传播 `TOMB`，撤销意图无需等待前驱即可持久化；
   - **汇点层终态顺序落定**：仅当前驱 $(e, s - 1)$ 已完成终态结算（`Executed` 或 `Cancelled`），且满足本地已知游标 $\text{known\_seq}[i][e] \ge s - 1$ 与下游汇点游标 $\text{sink\_seq}[e] \ge s - 1$ 时，后继 $(e, s)$ 才允许进入 `sink_active` 执行或跃迁至 `Cancelled` 终态并推进因果游标：
     $$\forall m, m_p \in \text{Msgs} : (\text{Entity}(m) = \text{Entity}(m_p) \land \text{Seq}(m) = \text{Seq}(m_p) + 1 \land \text{sink\_state}[m_p] = \text{Pending}) \implies \text{sink\_state}[m] = \text{Pending} \land m \notin \text{ActiveExec}$$
3. **跨时间桶因果游标传递**：
   当较早时间桶（如 $b = 0$）内的前驱任务 $(e, 1)$ 结算并经 `WholeBucketGC` 物理摘除后，节点仍保留按活跃实体索引的结算游标 `known_seq[i][e]`。为防止持有游标的节点在整桶回收后发生崩溃或超时围栏导致后续桶（如 $b = 1$）中的 $(e, 2)$ 丢失前驱结算证明，`FENCE`、`FENCE_ACK` 与 `REJOIN_SYNC` 控制报文均携带 `kseq` 向量并按实体分量执行 $\max$ 合并。

---

### 公理三：双守恒场与线性一致汇点代际围栏仲裁

协议在运行时维护两个正交的离散守恒场：**场 A（分片所有权场）** 管理未决任务的推进责任归属，**场 B（代际下游并发配额场）** 约束全集群同一时刻进入下游汇点执行的活跃请求总数。

#### 场 A：质量为 $1$ 的分片所有权场、`+2` 迟滞流转与代际围栏接管

1. **零故障原生单次派发（`StrictExactlyOnceNoFault`）与精确所有权质量守恒（`StrictOwnershipConservationInv`）**：
   - 在无故障配置（`EnableFaults = FALSE`）下，无需依赖下游幂等拦截，队列调度层的原始派发计数即满足 $\text{raw\_dispatch\_count}[m] \le 1$；
   - 在开启故障与移交的完整模型中，记未围栏活跃纪元成员集为 $V_{\text{live}} = \{i \in V : i \neq \text{sink\_fenced} \land \neg\text{fenced\_self}[i]\}$，每条消息的本地持有质量与尚未被接收端合入的在途移交质量之和恒满足：
     $$\text{LiveOwnerMass}(m) + \text{LiveHandoffMass}(m) \le 1$$
     且当 $\text{sink\_state}[m] = \text{Pending}$ 且 $V_{\text{live}}$ 内节点均收敛至当前 `sink_gen` 时，该质量之和精确等于 $1$。
2. **离散积压差迟滞门槛（$\ge 2$）**：
   节点 $i$ 仅在副本对端 $j \in R(m)$ 满足局部观测梯度 $\text{ActiveOwnedCount}(i) \ge \text{obs\_owned}[i][j] + 2$ 时，才原子释放本地 `owns[i][m]` 并通过单调版本 `handoff_ver` 的 `HANDOFF` 报文移交单个分片，避免积压差为 $1$ 时的对称往返乒乓，且移交过程无需暂停其他分片处理。
3. **零预言机探测、代际围栏接管与线性一致汇点互斥终态仲裁（`MonotoneSinkLatticeInv`）**：
   - **零预言机怀疑武装**：协议动作严禁读取对端存活真值 `alive[d]`。节点 $i$ 仅在本地存在面向对端 $d$ 的未决进展依赖 `NeedsPeerProgress(i, d)`（包括未确认同步报文、未满足的配额请求、或本地已持墓碑但仍在等待对端前驱结算的因果阻塞分片）且重传或 `PROBE` 未获响应时，才武装怀疑位 `probe_sent[i][d]` 并发起超时围栏接管 `TimeoutFencePeer(i, d)`。
   - **互斥终态的条件原子仲裁（非并半格）**：单条任务在下游汇点（`Sink`）的状态空间为 $\{\text{Pending}, \text{Executed}, \text{Cancelled}\}$。由于 `Executed` 与 `Cancelled` 是两个互斥且不可比较的吸收终态（不存在公用最小上界），终态裁决**不能**仅靠无协调并半格完成，而是显式依赖**共享的线性一致下游仲裁汇点（Linearizable `Sink`）**执行带代际围栏的条件原子转移（CAS）：
     - 汇点校验调用方代际围栏（$\text{node\_gen}[i] = \text{sink\_gen} \land i \neq \text{sink\_fenced}$），拒绝一切被围栏旧代节点的执行（`StartExec`/`FinishExec`）与撤销结算（`SuppressCancelled`/`IssueCancel`）写入；
     - 仅当 $\text{sink\_state}[m] = \text{Pending}$ 且不存在同消息在途活跃执行（$\neg\exists \text{req} \in \text{sink\_active} : \text{req.msg} = m$）及前驱因果已结清时，汇点才允许原子跃迁至 `Executed` 或 `Cancelled`；
     - 一旦跃迁至 `Executed` 或 `Cancelled`，状态即成为不可回退的吸收不动点，确保实际下游副作用至多发生一次（注：TLA+ 规约中沿用不变式标识符 `MonotoneSinkLatticeInv` 检查该偏序集上的单调吸收跃迁与至多一次副作用约束）：
       $$\forall m \in \text{Msgs} : \text{sink\_effect\_count}[m] \le 1 \land (\text{sink\_state}[m] = \text{Executed} \iff \text{sink\_effect\_count}[m] = 1)$$

#### 场 B：代际作用域下游并发配额守恒场

1. **精确代际配额守恒（`StrictPermitConservationInv`）与并发硬上界（`DownstreamBoundInv`）**：
   设下游允许的最大并发执行数为常数 $C_{\max} \ge 1$。在当前有效代际节点集合 $V_{\text{valid}} = \{i \in V : \text{node\_gen}[i] = \text{sink\_gen} \land \neg\text{fenced\_self}[i] \land i \neq \text{sink\_fenced}\}$ 上，本地闲置配额、在途未收讫有效代配额与下游正在执行的活跃请求数之和严格守恒：
   $$\text{IdleGenPermitSum} + \text{InFlightGenPermitSum} + |\text{sink\_active}| = C_{\max}$$
   节点仅在 $\text{local\_permit}[i] > \text{node\_inflight}[i]$ 时才可发起新的 `StartExec`，因此在任意丢包、重传、节点崩溃与集中到期流量下恒有 $|\text{sink\_active}| \le C_{\max}$。
2. **按需配额流转与纯本地单调轮次戳（`LocalPermitTurn`）**：
   节点仅在本地有就绪任务且无可用配额时发送 `NEED_PERMIT`，持配额节点仅在自身无就绪工作且观测到对端需求 `obs_ready[i][j] = TRUE` 时出让配额。针对非单调易失需求位 `obs_ready` 在网络乱序下的新旧轮次覆盖问题，协议使用零额外状态变量的纯本地单调轮次函数：
   $$\text{LocalPermitTurn}(i) = \text{node\_epoch}[i] + \sum_{k \in V} \left(\text{permit\_sent\_seq}[i][k] + \text{permit\_recv\_seq}[i][k]\right)$$
   配合同向 `pending_permit` 在途串行守卫与 `pkt.sent >= permit_recv_seq[dst][src]` 校验，消除在途 `PERMIT` 与新轮次 `NEED_PERMIT` 乱序超车导致的饥饿活锁。
3. **崩溃配额回收与重铸边界**：
   在 v0.1 形式化模型中，`TimeoutFencePeer` 在下游汇点旧代在途执行排空（`sink_active = {}`，崩溃节点的孤立在途请求可经 `AbortOrphanedExec` 中止清理）后，原子推进 `sink_gen` 并在存活代际重铸 $C_{\max}$ 配额，旧代节点持有的配额因代际失配自动作废。

---

### 公理四：单调撤销墓碑与整桶物理回收

1. **即时与延迟统一离散时间桶**：
   时间轴划分为单调递增的离散桶编号 $b \in \{0, 1, \dots, B_{\max}\}$（$b = 0$ 为即时桶，$b \ge 1$ 为延迟到期桶）。`AdvanceBucketClock` 单调递增 `mature_bucket` 以封口并解锁对应时间桶。
2. **队列层单调墓碑并半格与到期前零副作用抑制（`ZeroFaultCancelSuppressionInv`）**：
   副本间的撤销意图集合 `tombstones[r]` 按集合并 $\cup$ 单调传播。若某可撤销延迟任务在桶成熟前（`b > mature_bucket`）已在副本集完成墓碑写入（`cancelled_pre_mature[m] = TRUE`），活跃所有者在桶成熟且前驱因果就绪时直接通过 `SuppressCancelled` 结清任务并推进因果游标，不消耗 $C_{\max}$ 执行配额，不触发任何下游执行派发（`raw_dispatch_count[m] = 0`、`sink_effect_count[m] = 0`）。
3. **整桶物理回收（`WholeBucketGC`）与防僵尸复活水位（`NoZombieResurrectionInv`）**：
   当节点 $i$ 本地确认桶 $b$ 已封口（$b \le \text{mature\_bucket} \land \text{gc\_watermark}[i] = b - 1$）、本地持有的桶 $b$ 副本分片已全部进入 `settled_msgs[i]` 且无在途执行/移交、并收齐未围栏目标对端的 `SETTLE`/`TOMB` 传播回执后，节点 $i$ 原子推进 `gc_watermark[i] <- b`，一次性物理清空本地桶 $b$ 的 `durable_chunks`、`tombstones` 与 `settled_msgs`。
   所有增量数据报文（`HANDOFF`、`TOMB`、`SETTLE`）在接收端入口均执行 `MsgBucket(m) <= gc_watermark[dst]` 拦截并直接回执确认，保证已回收桶内的分片或墓碑绝不被迟到重复报文重新写入或执行（`NoZombieResurrectionInv`）。
   - *空间复杂度诚实边界*：整桶回收后，单节点的**桶历史回收状态**为 $O(1)$ 单个整数 `gc_watermark[i]`；但为支撑跨桶因果顺序校验，节点仍需驻留 **$O(|E_{\text{active}}|)$** 规模的活跃实体因果游标 `known_seq[i][e]`。

---

## 三、协议级 TLA+ 形式化验证矩阵

### 1. 形式化建模准则

- **零状态窥探（Zero-Oracle）**：节点动作仅读写自身局部变量、本地收到的网络报文及与下游 `Sink` 交互的围栏返回值，绝不读取对端 `alive[j]` 或全局故障计数器。
- **零外部 `CONSTRAINT` 剪枝**：所有有界资源与故障预算参数（`MaxInFlight`、`MaxDrops`、`MaxDups`、`MaxCrashes`、`MaxReboots`、`MaxPermitSeq`）均写在 `Next` 动作守卫内，13 个 `.cfg` 文件均不含任何 `CONSTRAINT` 或 `ACTION_CONSTRAINT` 子句，避免状态图截断掩盖死锁。
- **纯弱公平规约（Pure `WF_vars`）**：`FairSpec == Spec /\ Fairness` 仅使用 35 个 `WF_vars` 弱公平子句，零 `SF_vars` 强公平补丁；客户端撤销与网络/节点故障动作均保持不公平（Unfair），同时覆盖零故障、永久停机与崩溃重启恢复轨迹。
- **全量统一不变式集合**：全部 13 个 `.cfg` 配置文件均在**同一份未修改的** [formal/CausalQueueField.tla](formal/CausalQueueField.tla) 上统一开启全部 **10 项安全不变式**（`TypeOK`、`UnsettledReplicaDurabilityInv`、`StrictExactlyOnceNoFault`、`StrictOwnershipConservationInv`、`CausalOrderInv`、`DownstreamBoundInv`、`StrictPermitConservationInv`、`ZeroFaultCancelSuppressionInv`、`MonotoneSinkLatticeInv`、`NoZombieResurrectionInv`）与 **3 项时序活性性质**（`EventualSettlement`、`EventualBucketGC`、`EventualQuiescence`）。

### 2. 官方 Java `SANY2` + `TLC2` 十四项验证结果汇总

完整原始命令行输出与退出码记录见 [results/tlc_verification.txt](results/tlc_verification.txt)：

| 编号 | 配置文件 | 验证模式与覆盖重点 | 关键参数 | 验证统计与退出码 |
|---|---|---|---|---|
| 1 | [CausalQueueField.tla](formal/CausalQueueField.tla) | 官方 `SANY2` 静态语法、语义与 Lint 检查 | 1,889 行规约，10 项安全不变式 + 3 项活性性质 | **通过（`exit=0`）** |
| 2 | [CausalQueueField_Healthy.cfg](formal/CausalQueueField_Healthy.cfg) | 正向穷举切片 1：零故障核心场、同桶因果链 `1 -> 2`、`+2` 迟滞移交 `1 -> 3`、`CMax=1` 配额流转与整桶 GC | `Msgs={1,2,3}`, `CMax=1`, `MaxBucket=0`, `EnableFaults=FALSE` | **穷举通过（`exit=0`）**：`201,560` 生成状态，`65,804` 去重状态，深度 `52` |
| 3 | [CausalQueueField_CrossBucketCancel.cfg](formal/CausalQueueField_CrossBucketCancel.cfg) | 正向穷举切片 2：跨桶因果链（`Msg 1 @ b=0 -> Msg 2 @ b=1`）、可撤销因果后继、多并发配额 `CMax=2` 守恒与跨桶 GC 游标保持 | `Msgs={1,2}`, `CancellableMsgs={2}`, `CMax=2`, `MaxBucket=1`, `EnableFaults=FALSE` | **穷举通过（`exit=0`）**：`179,228` 生成状态，`44,702` 去重状态，深度 `34` |
| 4 | [CausalQueueField_DelayCancelGC.cfg](formal/CausalQueueField_DelayCancelGC.cfg) | 正向穷举切片 3：延迟桶成熟、到期执行与并发撤销竞态、`CMax=2` 配额守恒、丢包/重复包及整桶 GC 后迟到重复包过滤 | `Msgs={4}`, `CancellableMsgs={4}`, `CMax=2`, `MaxBucket=1`, `MaxDrops=1`, `MaxDups=1` | **穷举通过（`exit=0`）**：`174,817` 生成状态，`35,334` 去重状态，深度 `21` |
| 5 | [CausalQueueField_FaultTakeover.cfg](formal/CausalQueueField_FaultTakeover.cfg) | 正向穷举切片 4：跨桶因果链下初始持主兼持配额节点停机或假阳性超时围栏、`FENCE`/`REJOIN_SYNC` 跨桶 `known_seq` 传递与副本作用域安全追赶 | `Msgs={1,2}`, `CrashableNodes={1}`, `CMax=1`, `MaxBucket=1`, `MaxCrashes=1` | **穷举通过（`exit=0`）**：`2,815,252` 生成状态，`636,360` 去重状态，深度 `45` |
| 6 | [CausalQueueField_DelayFaultTakeover.cfg](formal/CausalQueueField_DelayFaultTakeover.cfg) | 正向穷举切片 5：可撤销延迟任务持主兼持配额节点停机或假阳性超时围栏、到期前后撤销与接管竞态、`Sink` 代际围栏与配额回收重铸 | `Msgs={4}`, `CancellableMsgs={4}`, `CrashableNodes={2}`, `CMax=1`, `MaxBucket=1`, `MaxCrashes=1` | **穷举通过（`exit=0`）**：`3,903,636` 生成状态，`779,084` 去重状态，深度 `29` |
| 7 | [CausalQueueField_CrashRebootFence.cfg](formal/CausalQueueField_CrashRebootFence.cfg) | 正向穷举切片 6：可撤销任务持主兼持配额节点崩溃重启恢复（`CrashNode -> RebootNode -> AbortOrphanedExec -> SinkHeal`）、执行与撤销全路径 `Sink` 代际围栏及重启追赶 | `Msgs={4}`, `CancellableMsgs={4}`, `CrashableNodes={2}`, `CMax=1`, `MaxBucket=0`, `MaxCrashes=1`, `MaxReboots=1` | **穷举通过（`exit=0`）**：`1,675,651` 生成状态，`352,884` 去重状态，深度 `28` |
| 8 | [CausalQueueField_Neg_NoGCWatermark.cfg](formal/CausalQueueField_Neg_NoGCWatermark.cfg) | 单开关负对照 1：基于切片 3 仅翻转 `EnableSafeGC = FALSE` | 关闭 `gc_watermark` 入口拦截 | **预期违例（`exit=12`）**：触发 `NoZombieResurrectionInv`（`24,536` 生成 / `7,535` 去重，深度 `10`） |
| 9 | [CausalQueueField_Neg_NoCausalBarrier.cfg](formal/CausalQueueField_Neg_NoCausalBarrier.cfg) | 单开关负对照 2：基于切片 1 仅翻转 `EnableCausalBarrier = FALSE` | 关闭执行路径前驱因果屏障 | **预期违例（`exit=12`）**：触发 `CausalOrderInv`（`3` 生成 / `3` 去重，深度 `2`） |
| 10 | [CausalQueueField_Neg_NoCancelBarrier.cfg](formal/CausalQueueField_Neg_NoCancelBarrier.cfg) | 单开关负对照 3：基于切片 2 仅翻转 `EnableCancelBarrier = FALSE` | 关闭撤销结算路径前驱因果屏障 | **预期违例（`exit=12`）**：触发 `CausalOrderInv`（`18` 生成 / `15` 去重，深度 `3`） |
| 11 | [CausalQueueField_Neg_NoTakeover.cfg](formal/CausalQueueField_Neg_NoTakeover.cfg) | 单开关负对照 4：基于切片 4 仅翻转 `EnableTakeover = FALSE` | 关闭超时围栏接管与配额重铸 | **预期死锁（`exit=11`）**：触发 `Deadlock reached` 永久停机停滞（`156` 生成 / `84` 去重，深度 `5`） |
| 12 | [CausalQueueField_Neg_NoPermitConservation.cfg](formal/CausalQueueField_Neg_NoPermitConservation.cfg) | 单开关负对照 5：基于切片 1 仅翻转 `EnablePermitConservation = FALSE` | 关闭下游并发配额守恒约束 | **预期违例（`exit=12`）**：触发 `DownstreamBoundInv`（`8` 生成 / `7` 去重，深度 `3`） |
| 13 | [CausalQueueField_CombinedSim.cfg](formal/CausalQueueField_CombinedSim.cfg) | 全特性无切片多故障随机轨迹抽样 A：故障目标节点 1（`-workers 10 -simulate num=2500`） | `Msgs={1,2,3,4}`, `CancellableMsgs={2,4}`, `CrashableNodes={1}`, `CMax=2`, `MaxBucket=1`, `MaxDrops=2`, `MaxDups=2`, `MaxCrashes=1`, `MaxReboots=1` | **抽样通过（`exit=0`）**：`25,000` 条完整轨迹，校验 `3,536,668` 个状态 |
| 14 | [CausalQueueField_CombinedSim_Node2.cfg](formal/CausalQueueField_CombinedSim_Node2.cfg) | 全特性无切片多故障随机轨迹抽样 B：故障目标节点 2（`-workers 10 -simulate num=2500`） | `Msgs={1,2,3,4}`, `CancellableMsgs={2,4}`, `CrashableNodes={2}`, `CMax=2`, `MaxBucket=1`, `MaxDrops=2`, `MaxDups=2`, `MaxCrashes=1`, `MaxReboots=1` | **抽样通过（`exit=0`）**：`25,000` 条完整轨迹，校验 `3,778,205` 个状态 |

### 3. 形式化验证与协议审阅捕获并闭环的关键缺陷

1. **撤销终态结算绕过前驱因果屏障（`EnableCancelBarrier` 闭环）**：
   若仅在执行路径（`StartExec`）检查前驱 $(e, s-1)$ 是否结清，而允许后继 $(e, s)$ 在收到撤销请求或到期抑制时无条件跃迁至 `Sink` 的 `Cancelled` 终态并推进 `sink_seq`，会导致前驱仍在途未决而后继已落定终态的因果倒置。修复后将「队列层非阻塞记录 `tombstones`」与「汇点层受前驱屏障保护的 `Cancelled` 终态结算」解耦，并新增 `CausalQueueField_Neg_NoCancelBarrier.cfg` 负对照固化验证。
2. **跨桶物理回收叠加节点围栏接管时的因果游标丢失**：
   当 `(e=1, seq=1, b=0)` 在节点 1 结算并触发桶 0 `WholeBucketGC` 后，桶 0 的 `settled_msgs` 已被物理摘除，仅 `known_seq[1][1] = 1` 保有结算记录。若此时节点 1 崩溃或被超时围栏，而 `FENCE` / `FENCE_ACK` / `REJOIN_SYNC` 报文未携带 `known_seq`，接管节点将因无法得知 `seq=1` 已结清而使位于桶 1 的 `(e=1, seq=2, b=1)` 永久死锁。在围栏与重连同步报文中加入按分量取 $\max$ 的 `kseq` 向量后，由切片 2 与切片 4 穷举验证闭合。
3. **$k < N$ 副本拓扑下非副本 `REJOIN_SYNC` 水位误删未决分片**：
   在 $N=3, k=2$ 下，不含某消息 $m$ 副本的第三节点可能早已将自身空桶推进至 `gc_watermark = b`。若重连或自围栏节点无差别按任意发送方的 `pkt.wm` 清理本地桶 $b$ 的 `durable_chunks`，在特定假阳性围栏叠加另一副本崩溃轨迹下会破坏未决副本持久性。改为仅接受 `src \in MsgReplicas(m)` 的水位结算确认并新增 `UnsettledReplicaDurabilityInv` 后彻底杜绝该路径。
4. **撤销路径缺少下游汇点代际围栏与在途执行互斥检查**：
   若被围栏的慢节点或重启前残留在途动作仍能直接调用撤销路径改写 `sink_state`，可能与新代节点正在进行的 `StartExec` 发生竞态。修复后 `StartExec`、`FinishExec`、`SuppressCancelled` 与 `IssueCancel` 统一校验 `node_gen = sink_gen /\ sink_fenced /= i` 及 `sink_active` 互斥条件，由切片 5 与切片 6 穷举验证。
5. **在途 `PERMIT` 与新轮次 `NEED_PERMIT` 网络乱序超车活锁**：
   多故障联合抽样曾捕获在途 `PERMIT` 迟到清零新一轮 `obs_ready` 需求位导致的配额滞留活锁；通过纯本地单调轮次函数 `LocalPermitTurn(i)` 与同向在途 `pending_permit` 串行守卫闭环。
6. **`SETTLE` 乱序超车 `HANDOFF_ACK` 叠加代际围栏回收时的已结算分片重认领死锁**：
   当节点 $A$ 将分片 $m$ 异步移交至副本 $B$（`pending_handoff[A].msg = m`）后，$B$ 可在 `HANDOFF_ACK(m)` 丢包或尚在途时已完成 $m$ 结算并将 `SETTLE(m)` 先行送达 $A$。若此后 $B$ 停机或被超时围栏，而所有权回收分支（`TimeoutFencePeer`、`ApplyPacket("FENCE")`、`SinkHeal` 或感知对端被围栏的本地自愈路径）仅按 `pending_handoff.msg = m` 回收 `owns[A][m]` 却未排除 `m \in settled_msgs` 及 `MsgBucket(m) <= gc_watermark`，会使已结清分片幽灵重获 `owns = TRUE` 并永久阻塞 `WholeBucketGC`。该缺陷由针对节点 2 的全特性联合抽样（`CausalQueueField_CombinedSim_Node2.cfg`）捕获；通过在收到 `SETTLE(m)` 时同步清理匹配的 `pending_handoff`、在全部 5 处所有权回收与重启自愈分支显式校验 `settled_msgs` / `gc_watermark` 并在 `StrictOwnershipConservationInv` 中强化「已入 `settled_msgs` 分片严禁残留 `owns` 或活跃 `pending_handoff`」闭环，双故障目标节点共 `50,000` 条完整轨迹全部零错误通过。

---

## 四、前置假设、适用边界与已知限制

以下前提与限制是本协议成立的边界条件，工程评估与接入时须如实对照：

1. **不提供跨独立实体的全局严格全序**：
   协议仅保证同一 `entity_id` 内部的单调序号因果顺序。对于要求任意无关实体事件之间具备全局唯一严格全序的场景（例如单流全局定序复制日志），必须使用中心定序器或共识日志。
2. **不提供跨实体多键原子互斥事务**：
   跨多个独立 `entity_id` 的同步原子状态变更属于非单调多方共识问题，不在本协议覆盖范围内。
3. **强依赖线性一致的下游仲裁汇点（Linearizable `Sink`）**：
   队列层的无锁并发流转与超时自动接管，以「下游汇点能够原子校验代际围栏（`sink_gen`）并对单条任务执行 `Pending -> Executed | Cancelled` 条件原子转移（CAS）」为前提。若下游是完全不支持幂等键与版本围栏的裸外部副作用接口，在节点超时接管临界点只能退化为至少一次投递（At-Least-Once）。
4. **容错预算、有界代际模型与排空接管假设**：
   - 持久性容错上限严格受限于 $f \le k - 1$（模型验证参数为 $N = 3, k = 2, f = 1$）；若同一分片的全部 $k$ 个副本同时永久损毁，未同步分片不可恢复。
   - v0.1 形式化规约为控制状态空间有限，采用单次纪元跃迁模型（$\text{gen} \in \{0, 1\}$），并在 `TimeoutFencePeer` 中要求下游旧代在途活跃执行排空（`sink_active = {}`）后重铸 $C_{\max}$ 配额；在该单纪元有界模型下，因网络假阳性超时被围栏的未重启存活节点进入只读退位态（退还所有权与配额，仅响应同步与回收水位回执）。工程生产实现支持连续多次故障与假阳性恢复时，需将 `gen` 扩展为 64 位单调持久纪元号，允许被误围栏的存活节点在排空旧代在途任务并完成 `known_seq` / `settled_msgs` 追赶后以新纪元重新注册入场，同时将全局并发配额拆分为带独立租约与槽位代际的 `(slot_id, slot_gen)` 逐槽位围栏，避免单个慢执行阻塞全量接管。
5. **时间桶分辨率与跨节点物理时钟偏斜约束**：
   配额守恒与分片所有权流转本身不依赖物理时钟，但**延迟时间桶（$b \ge 1$）的封口与成熟依赖粗粒度时间桶推进**。最小定时精度受桶宽度 $\Delta t$ 限制，且工程部署要求跨节点物理时钟偏斜小于桶封口安全裕度（结合单调时钟与拒绝写入已封口桶 `b <= mature_bucket` 校验）。
6. **活跃实体游标空间复杂度与单实体串行吞吐上限**：
   - 整桶回收将桶载荷与墓碑历史压缩为单节点 $O(1)$ 水位整数，但跨桶因果校验所需的 `known_seq[i][e]` 随活跃实体规模呈 **$O(|E_{\text{active}}|)$** 增长，工程上需为长期静默的冷实体设计租约过期或快照归档机制。
   - 同一 `entity_id` 内严格串行等待前驱终态结算，单实体吞吐上限受限于 $1 / L_{\text{sink}}$（$L_{\text{sink}}$ 为单次下游结算往返延迟），高吞吐聚合热点需在建模层拆分为多个独立子实体键。
7. **本仓库 v0.1 交付边界**：
   本仓库当前仅交付协议级 TLA+ 形式化规约、模型检验配置矩阵、验证记录与理论边界说明；磁盘分段 WAL 存储引擎（须严格落实刷盘先于发包）、网络传输层及跨子系统本地原子 Outbox 属于待实现的工程落地范畴。
