[English](../../AXIOMS.md) | **简体中文**

# 因果队列与延迟调度场公理规约（Causal Queue & Delay Field Axioms v0.1）

本文档定义 **因果队列与延迟调度场（Causal Queue & Delay Field, v0.1）** 的形式化公理假设、协议状态转移约束、安全与活性不变式、权威 23 项 `SANY2` / `TLC2` 验证矩阵及工程适用与模型–原型一致性边界。规约见 [formal/CausalQueueField.tla](../../formal/CausalQueueField.tla)，原始输出见 [results/tlc_verification.txt](../../results/tlc_verification.txt)，代数归约推导见 [THEORY.md](./THEORY.md)。

---

## 一、设计背景与协议目标

在存在丢包、重复、乱序与节点崩溃的异步分布式环境中，同时提供实体内因果顺序、可撤销延迟调度、历史元数据物理回收与下游并发容量保护通常面临四项张力：

1. **写入路径单主串行协调**：分区单主在网络抖动或故障切换时会引入选主停顿与写入尾延迟波动。
2. **无关实体共享全局全序耦合**：多数状态机仅需同一 `entity_id` 内因果有序，不同实体彼此可交换。
3. **全局暂停式重平衡与集中到期冲击**：整组暂停重分配引发吞吐抖动；大量延迟任务同桶成熟时缺乏集群并发上限会击穿下游容量 $C_{\max}$。
4. **墓碑累积与跨桶因果回收冲突**：逐条保留去重/墓碑元数据会随运行时间单调增长，而粗暴按桶删除又会破坏跨桶前驱校验或误删未决副本。

本规约在不引入分区选主、全局暂停式重平衡或跨实体全局排序树的前提下，围绕四条正交公理构建有界模型：

| 协议维度 | 形式化机制 | 核心不变式与边界 |
|---|---|---|
| 持久性与无主写入 | **公理一**：无主 $k$ 副本不可变落盘（$`N=3, k=2, f=1`$）+ 副本作用域追赶 | `UnsettledReplicaDurabilityInv`（容忍 $f = k - 1$ 故障；发包前本地刷盘仅保护本地恢复，无存储层写 Quorum） |
| 局部因果顺序 | **公理二**：单实体 $`(\text{entity\_id}, \text{seq})`$ 执行与撤销双路径前驱屏障 | `CausalOrderInv`（无关实体并发可交换；同实体前驱未结清前严禁后继执行或落定 `Cancelled`） |
| 负载均衡、接管与并发反压 | **公理三**：双守恒场（质量为 $1$ 的分片所有权 + 代际 $C_{\max}$ 并发配额）+ 线性一致 `Sink` 代际围栏 CAS | `StrictOwnershipConservationInv`、`StrictPermitConservationInv`、`DownstreamBoundInv`、`PermitTurnDedupInv`、`SinkActivePendingInv`、`MonotoneSinkLatticeInv` |
| 可撤销延迟桶与物理回收 | **公理四**：单调墓碑并半格 + 副本作用域整桶 GC + 跨桶实体游标 + 冷启观察者同步 | `ZeroFaultCancelSuppressionInv`、`NoZombieResurrectionInv`、`ObserverWriteGuardInv`、`ReplicaGCInv`（$O(1)$ 桶水位 + $O(\lvert E_{\text{active}} \rvert)$ 实体游标） |

---

## 二、四条核心公理与形式化不变式

### 公理一：无主 $k$ 副本不可变落盘与副本作用域安全追赶

设集群节点集合为 $V$（$`|V| = N = 3`$）。每条不可变任务 $m$ 具有确定性副本集 $R(m) \subseteq V$（$`|R(m)| = k = 2`$）、离散到期桶 $`b = \text{MsgBucket}(m) \in \{0, \dots, B_{\max}\}`$ 与初始活跃所有者 $\text{MsgInitOwner}(m) \in R(m)$：

1. **无主多副本持久化前提**：消息不经过单主定序器，直接作为不可变载荷块写入 $R(m)$ 的本地持久存储 `durable_chunks[i]`。`Init` 从**两份副本已存在**开始；发包/回执前本地刷盘仅保护本地恢复，存储层不设跨副本写入法定人数门禁（传播前唯一副本连同节点一并丢失属于明确披露的物理边界，见第四节）。普通重启保留持久数据；冷启切片显式丢失本地分片、墓碑与逐消息结算缓存。
2. **鸽笼原理持久性不变式（`UnsettledReplicaDurabilityInv`）**：在最多 $f = k - 1$（$`N=3, k=2`$ 时 $f=1$）个节点崩溃或被永久假阳性围栏时，对所有未决任务恒有 $|R(m) \setminus F| \ge 1$：

   $`\displaystyle \forall m \in \text{Msgs} : \text{sink\_state}[m] = \text{Pending} \implies \exists i \in R(m) : \text{alive}[i] \land m \in \text{durable\_chunks}[i]`$

3. **副本作用域追赶约束**：在 $k < N$ 下，`gc_watermark[src]` 仅证明 `src` 自身副本集内的分片已结清。被围栏或重启追赶节点 `dst` 处理 `REJOIN_SYNC` 时，仅当 $m \in \text{pkt.settled}$ 或 $\text{src} \in R(m) \land \text{MsgBucket}(m) \le \text{pkt.wm}$ 才将本地 $m$ 记为已结清，严禁依据非副本桶水位删除未决本地载荷。

---

### 公理二：单实体因果偏序与双路径前驱结算屏障

每条消息携带实体因果坐标 $(e, s) = (\text{MsgEntity}(m), \text{MsgSeq}(m))$，定义严格的实体内偏序：
```math
m_1 \prec m_2 \iff \text{MsgEntity}(m_1) = \text{MsgEntity}(m_2) \land \text{MsgSeq}(m_1) < \text{MsgSeq}(m_2)
```

1. **跨实体可交换并发**：$\text{MsgEntity}(m_1) \neq \text{MsgEntity}(m_2)$ 的消息在协议层无顺序约束，可在任意副本并发结算。
2. **执行与撤销双路径前驱屏障（`CausalOrderInv`）**：同实体后继 $(e, s)$（$s > 1$）在执行准入（`StartExec`，`EnableCausalBarrier`）与撤销终态结算（`SuppressCancelled`、`IssueCancel`，`EnableCancelBarrier`）双路径上均受前驱屏障约束：
   - **队列层非阻塞墓碑记录**：撤销请求立即以集合并 $`\text{tombstones}[r] \leftarrow \text{tombstones}[r] \cup \{m\}`$ 落盘并异步传播 `TOMB`，无需等待前驱。
   - **汇点层有序终态结算**：在从 `0` 起连续前驱闭合的前提下（`ASSUME` 约束），仅当前驱 $(e, s-1)$ 已达终态（`Executed` 或 `Cancelled`）且 $`\text{known\_seq}[i][e] \ge s - 1 \land \text{sink\_seq}[e] \ge s - 1`$ 时，$(e, s)$ 才可进入 `sink_active` 或转移至 `Cancelled` 并推进 `sink_seq[e]`：

     $`\displaystyle \forall m, m_p \in \text{Msgs} : (\text{Entity}(m) = \text{Entity}(m_p) \land \text{Seq}(m) = \text{Seq}(m_p) + 1 \land \text{sink\_state}[m_p] = \text{Pending}) \implies \text{sink\_state}[m] = \text{Pending} \land m \notin \text{ActiveExec}`$

3. **跨桶因果游标传递**：早期时间桶经 `WholeBucketGC` 物理删除后，节点保留按活跃实体索引的 `known_seq[i][e]`，并在 `FENCE`、`FENCE_ACK` 与 `REJOIN_SYNC` 中携带 `kseq` 按分量取 $\max$ 合并，防止崩溃/接管后后续桶任务丢失前驱结算证明。

---

### 公理三：双守恒场与线性一致汇点代际围栏仲裁

协议维护两个正交离散守恒场：**场 A**（分片所有权场）与 **场 B**（代际下游并发配额场）。v0.1 单纪元全局代际模型与配套原型按桶/按槽实现的差异详见第四节。

#### 场 A：质量为 $1$ 的分片所有权场、`+2` 迟滞流转与代际围栏接管

1. **零故障原生单发（`StrictExactlyOnceNoFault`）与所有权质量守恒（`StrictOwnershipConservationInv`）**：
   - `EnableFaults = FALSE` 时，队列调度层原生派发次数即满足 $`\text{raw\_dispatch\_count}[m] \le 1`$，无需依赖下游去重。
   - 在未围栏活跃纪元成员集 $`V_{\text{live}} = \{i \in V : i \neq \text{sink\_fenced} \land \neg\text{fenced\_self}[i]\}`$ 上，每条消息恒满足：

     $`\displaystyle \text{LiveOwnerMass}(m) + \text{LiveHandoffMass}(m) \le 1`$

     当 $`\text{sink\_state}[m] = \text{Pending}`$ 且 $V_{\text{live}}$ 全部收敛到当前 `sink_gen` 时恰好等于 $1$。已进入 `settled_msgs` 的分片严禁残留 `owns` 或活跃 `pending_handoff`。
2. **离散 `+2` 积压迟滞与单跳移交范围**：仅当副本对端 $j \in R(m)$ 满足 $`\text{ActiveOwnedCount}(i) \ge \text{obs\_owned}[i][j] + 2`$ 时，节点 $i$ 才原子释放 `owns[i][m]` 并发送带单调 `handoff_ver` 的 `HANDOFF`，消除差值为 $1$ 时的乒乓振荡且不暂停其他分片。v0.1 规约基于静态初始桶 $0$ 计数 `InitialOwnedCount` 验证单跳移交（`handoff_ver` $\in \{0,1\}$）。
3. **零预言机探测、代际围栏接管与线性一致 `Sink` CAS（`SinkActivePendingInv`、`MonotoneSinkLatticeInv`）**：
   - **零预言机怀疑武装**：动作绝不读取 `alive[d]`。仅当节点 $i$ 本地对 $d \in \text{CrashableNodes}$ 存在未决推进依赖 `NeedsPeerProgress(i, d)`（未确认同步、未满足配额需求或本地已有墓碑但等待对端前驱结算）且重传/`PROBE` 无应答时，才武装 `probe_sent[i][d]` 并触发 `TimeoutFencePeer(i, d)`。
   - **互斥终态条件原子仲裁（非并半格）**：单任务在 `Sink` 的状态空间为 $`\{\text{Pending}, \text{Executed}, \text{Cancelled}\}`$。由于 `Executed` 与 `Cancelled` 是不可比较的互斥吸收终态（无最小上界），终态仲裁显式依赖**共享线性一致 `Sink`** 执行代际围栏 CAS：
     - **执行准入（`StartExec`，`EnableStartExecGuard`，`SinkActivePendingInv`）**：校验有效围栏（$`\text{node\_gen}[i] = \text{sink\_gen} \land i \neq \text{sink\_fenced}`$）、前驱屏障、$`\text{sink\_state}[m] = \text{Pending}`$ 且 `sink_active` 无同消息在途执行后，才准入 `sink_active` 并递增 `node_inflight[i]`；若已处终态则不改 `sink_active`/`node_inflight`，直接回传 `sink_seq[e]` 供本地结清。
     - **执行完成（`FinishExec`）**：要求持有匹配的活跃令牌 $`\text{req} \in \text{sink\_active}`$、有效令牌围栏（$`\text{req.gen} = \text{sink\_gen} \land \text{req.node} \neq \text{sink\_fenced}`$）且 $`\text{sink\_state}[m] = \text{Pending}`$，原子跃迁至 `Executed`（产生 $1$ 次副作用并推进 `sink_seq[e]`）并移除令牌。
     - **撤销结算（`SuppressCancelled` / `IssueCancel`）**：要求桶已成熟（$`\text{MsgBucket}(m) \le \text{mature\_bucket}`$）、调用方围栏有效、$`\text{sink\_state}[m] = \text{Pending}`$、无同消息 `sink_active` 且前驱已结清（$`\text{sink\_seq}[e] \ge \text{MsgSeq}(m) - 1`$），原子跃迁至 `Cancelled` 并推进 `sink_seq[e]`。
     - **吸收不动点（`MonotoneSinkLatticeInv`）**：终态不可回退，保证下游副作用至多执行一次：

       $`\displaystyle \forall m \in \text{Msgs} : \text{sink\_effect\_count}[m] \le 1 \land (\text{sink\_state}[m] = \text{Executed} \iff \text{sink\_effect\_count}[m] = 1)`$

#### 场 B：代际下游并发配额守恒场

1. **代际配额精确守恒（`StrictPermitConservationInv`）与硬上限（`DownstreamBoundInv`）**：在有效代际成员集 $`V_{\text{valid}} = \{i \in V : \text{node\_gen}[i] = \text{sink\_gen} \land \neg\text{fenced\_self}[i] \land i \neq \text{sink\_fenced}\}`$ 上，空闲、在途与活跃配额对常量 $C_{\max} \ge 1$ 严格守恒：

   $`\displaystyle \text{IdleGenPermitSum} + \text{InFlightGenPermitSum} + |\text{sink\_active}| = C_{\max}`$

   `StartExec` 要求 $`\text{local\_permit}[i] > \text{node\_inflight}[i]`$，在配置故障预算内恒满足 $`|\text{sink\_active}| \le C_{\max}`$。
2. **配额让渡迟滞（`EnablePermitHysteresis`）与代际持久轮次去重（`EnablePermitTurnDedup`、`PermitTurnDedupInv`）**：
   - **余量/工作量让渡迟滞**：观测到对端需求、持有空闲配额（`local_permit > node_inflight`）且无待确认转移时，提供方可在余量 $L_i > R_i$（$L_i$ 为持有总量含在用，$R_i$ 为就绪未执行任务数）或竞争下完成工作量 $Q \ge 1$ 后让渡。同化身 `FinishExec` 将 `exec_since_grant` 递增至 `PermitYieldQuantum`（切片取 `1`；`0` 关闭工作量分支）；新授配额或围栏将其清零，重复包不清零。让渡时记录 `last_permit_turn` 并消费 `obs_ready`。
   - **纯本地单调轮次戳（`LocalPermitTurn`）**：

     $`\displaystyle \text{LocalPermitTurn}(i) = \text{node\_epoch}[i] + \sum_{k \in V} \left(\text{permit\_sent\_seq}[i][k] + \text{permit\_recv\_seq}[i][k]\right)`$

   - **发端串行守卫与收端持久水位**：`SendNeedPermit(i, j)` 要求对 `j` 无在途配额转移，`SendProbe(i, d)` 要求 `~HasActiveSyncTo(i, d)`，二者均携带 `(turn, sent)`。接收端在同代 `CrashNode` 与未围栏 `SinkHeal` 期间持久保留 `(obs_ready, rx_permit_turn, last_permit_turn)`，**仅**在代际切换或被围栏退位时重置为 `(FALSE, -1, -1)`（`TimeoutFencePeer`、汇点围栏拒绝、新代 `FENCE`、`REJOIN_SYNC` 或围栏/换代 `SinkHeal`）。
   - **入站 `NEED_PERMIT` / `PROBE` 去重与三分支 `PERMIT_ACK`**：同代未围栏入站 `NEED_PERMIT`/`PROBE(need=TRUE)` 仅在 `pkt.sent >= permit_recv_seq[dst][src] /\ pkt.turn > rx_permit_turn[dst][src]` 时置位 `obs_ready` 并推进 `rx_permit_turn`（重复/迟到包仍幂等回执但不重燃 `obs_ready`）。匹配 `PERMIT_ACK` 清除 `pending_permit` 与 `probe_sent`，随后：① `pkt.ready /\ pkt.turn > rx_permit_turn` 置位 `obs_ready` 并推进 `rx_permit_turn`；② `~pkt.ready /\ pkt.turn > rx_permit_turn` 仅清零 `obs_ready` **而不推进 `rx_permit_turn`**（避免后续到期桶以同一收讫后轮次发出的新 `NEED_PERMIT` 被饿死）；③ `pkt.turn <= rx_permit_turn` 保持不变。丢包 `PERMIT` 由 `RetransmitPermit` 重传恢复。安全不变式：

     $`\displaystyle \forall i, j \in V : \text{last\_permit\_turn}[i][j] \le \text{rx\_permit\_turn}[i][j] \land (\text{obs\_ready}[i][j] \implies \text{rx\_permit\_turn}[i][j] > \text{last\_permit\_turn}[i][j]) \land \text{permit\_sent\_seq}[i][j] \le \text{rx\_permit\_turn}[i][j] + 1`$

3. **崩溃配额回收与重铸边界**：v0.1 中 `TimeoutFencePeer` 等待下游旧代在途执行排空（`sink_active = {}`，崩溃节点孤儿请求经 `AbortOrphanedExec` 清理），随后原子递增 `sink_gen` 并在新代重铸 $C_{\max}$ 个配额（旧代配额因代际不匹配自动失效）。

---

### 公理四：单调撤销墓碑、整桶物理回收与冷启观察者恢复

1. **统一离散时间桶**：时间轴划分为单调桶号 $`b \in \{0, \dots, B_{\max}\}`$（$b=0$ 即时桶，$b \ge 1$ 延迟桶），由 `AdvanceBucketClock` 单调递增 `mature_bucket`，在有界跨节点时钟偏斜下封口 `b <= mature_bucket`。
2. **单调墓碑与到期前零副作用抑制（`ZeroFaultCancelSuppressionInv`）**：`tombstones[r]` 按集合并 $\cup$ 传播。若可撤销任务在桶成熟前已在全部 $R(m)$ 副本落盘墓碑（`cancelled_pre_mature[m]`），则桶成熟且前驱就绪后由活跃所有者经 `SuppressCancelled` 直接结清，不消耗 $C_{\max}$ 配额且零下游派发（`raw_dispatch_count[m] = 0`，`sink_effect_count[m] = 0`）。（未在本规约建模的原型 `SupersededByCoalesce` 扩展见第四节。）
3. **整桶物理回收（`WholeBucketGC`）与防僵尸复活水位（`NoZombieResurrectionInv`）**：节点 $i$ 确认桶 $b$ 已封口（$`b \le \text{mature\_bucket} \land \text{gc\_watermark}[i] = b - 1`$）、本地桶 $b$ 副本全部进入 `settled_msgs[i]` 且无在途执行/移交、并收齐所有未围栏对端的 `SETTLE`/`TOMB` 回执后，原子推进 `gc_watermark[i] <- b` 并物理清空桶 $b$ 的 `durable_chunks`、`tombstones` 与 `settled_msgs`。非观察者态下，来自已围栏发端的 `HANDOFF`/`TOMB`/`SETTLE` 直接回传 `REJOIN_SYNC` 且不改本地状态；来自未围栏发端且 `MsgBucket(m) <= gc_watermark[dst]` 时，`HANDOFF`/`TOMB` 直接回执而不回写已回收桶，`SETTLE` 仅清理匹配 `pending_handoff`、按 $\max$ 合并 `known_seq` 并回执。单节点桶回收水位为 $O(1)$，跨桶活跃实体游标为 $O(|E_{\text{active}}|)$。
4. **冷启观察者恢复（`ColdStartObserver`、`ObserverWriteGuardInv`、`ReplicaGCInv`）**：冷启节点进入 `ColdStartObserver`（准入要求 RPC 排空、无待决移交/转移、无有效本地配额），由 `EnableObserverGuard` 阻止执行、撤销、抑制、移交、配额转移、围栏与 GC（`ObserverWriteGuardInv` 校验零活跃请求、本地配额、在途计数与待决转移）。恢复通过点对点 `RECOVERY_SYNC_REQ` / `RECOVERY_SYNC_SNAP` 完成，不依赖先发生超时围栏：各对端返回代际、水位、结算向量及水位之上的共享分片/墓碑；`ApplyRecoverySync` 按双下界过滤、与汇点代际及结算前缀对齐，仅在所分配步骤全部恢复或结清后退出观察态；`SinkHeal` 在写入前重建同步义务。非副本水位不可认证结算；`ReplicaGCInv` 捕获任一未决副本落入 GC 下界的情形（即便另一副本仍存活）。（原型传输细节见第四节。）

---

## 三、协议级 TLA+ 形式化验证矩阵

### 1. 形式化建模原则

- **零状态窥探（Zero-Oracle）与单纪元候选集上界**：节点动作只读写本地状态、收到的网络包与 `Sink` 围栏返回值（绝不读取 `alive[j]` 或全局故障计数）。v0.1 单纪元模型（$\text{sink\_gen} \in \{0,1\}$）通过 `ASSUME Cardinality(CrashableNodes) <= 1` 限定全局至多 $1$ 个故障/探测候选节点；跨多候选节点连续容错需扩展至多纪元（$\text{gen} \in \mathbb{N}$）。
- **零外部 `CONSTRAINT` 剪枝与纯弱公平性**：资源与故障预算（`MaxInFlight`、`MaxDrops`、`MaxDups`、`MaxCrashes`、`MaxReboots`、`MaxPermitSeq`）均写入 `Next` 守卫；全部 22 个 `.cfg` 零 `CONSTRAINT`、零 `ACTION_CONSTRAINT`、零 `SF_vars`。`FairSpec` 仅对协议推进施加弱公平（`WF_vars`，含冷启请求与双向投递）；故障、重启与客户端撤销均不施加公平性。弱公平作用于整体推进动作，在持续补充的异构需求下不能为每个申请方限定等待时间；逐请求方无饥饿需单独验证。
- **不变式与活性性质（含条件门控）**：全部 22 个 `.cfg` 针对同一份未修改的 [formal/CausalQueueField.tla](../../formal/CausalQueueField.tla) 挂载 **12 项共同安全不变式**（`TypeOK`、`UnsettledReplicaDurabilityInv`、`StrictExactlyOnceNoFault`、`StrictOwnershipConservationInv`、`CausalOrderInv`、`DownstreamBoundInv`、`StrictPermitConservationInv`、`PermitTurnDedupInv`、`ZeroFaultCancelSuppressionInv`、`SinkActivePendingInv`、`MonotoneSinkLatticeInv`、`NoZombieResurrectionInv`）与 **3 项时序活性性质**（`EventualSettlement` / `AllTasksEventuallySettled` [同一公式]、`EventualBucketGC`、`EventualQuiescence`）。条件门控：`StrictExactlyOnceNoFault` 受 `~EnableFaults` 门控；`StrictOwnershipConservationInv` 受 `EnableSafeGC` 门控；`StrictPermitConservationInv`、`PermitTurnDedupInv` 及 `DownstreamBoundInv` 中的 `ActiveGenPermitSum <= CMax` 受 `EnablePermitConservation` 门控（`Cardinality(sink_active) <= CMax` 与 `SinkActivePendingInv` 无条件生效）；`ZeroFaultCancelSuppressionInv` 以 `cancelled_pre_mature[m]` 为前件。切片 9–10 与负对照 8–9 额外挂载 `ObserverWriteGuardInv` 与 `ReplicaGCInv`，切片 9 与负对照 8 额外挂载 `PermitPingPongInv`。

### 2. 官方 SANY2 / TLC2 验证矩阵

完整原始输出与 `tla2tools.jar` SHA-256 见 [results/tlc_verification.txt](../../results/tlc_verification.txt)。全部 **10 个正向穷举切片**共检验 **`10,338,184` 生成 / `2,255,376` 去重状态**（`exit=0`）；全部 **3 组有界深度抽样**共校验 **`75,000` 条轨迹 / `10,779,795` 状态**（`depth <= 100`，`exit=0`）。

穷举格式：`生成 / 去重 / 深度`（负对照在反例处停止）。抽样格式：`检查状态 / 轨迹 / 深度上限`（不提供去重数或活性证明）。

| 编号 | 配置文件 | 验证模式与覆盖重点 | 关键参数 | 验证统计与退出码 |
|---|---|---|---|---|
| 1 | [CausalQueueField.tla](../../formal/CausalQueueField.tla) | `SANY2` | 语法、语义及静态检查 | `exit=0` |
| 2 | [CausalQueueField_Healthy.cfg](../../formal/CausalQueueField_Healthy.cfg) | 正向穷举切片 1：零故障核心场、同桶因果链 `1 -> 2`、`+2` 迟滞移交 `1 -> 3`、`CMax=1` 配额流转与整桶 GC | `Msgs={1,2,3}`, `CMax=1`, `MaxBucket=0`, `EnableFaults=FALSE` | `exit=0` · 409,476 / 129,164 / 55 |
| 3 | [CausalQueueField_CrossBucketCancel.cfg](../../formal/CausalQueueField_CrossBucketCancel.cfg) | 正向穷举切片 2：跨桶因果链（`Msg 1 @ b=0 -> Msg 2 @ b=1`）、可撤销因果后继、`CMax=2` 配额守恒与跨桶 GC 游标保持 | `Msgs={1,2}`, `CancellableMsgs={2}`, `CMax=2`, `MaxBucket=1`, `EnableFaults=FALSE` | `exit=0` · 181,520 / 43,870 / 33 |
| 4 | [CausalQueueField_DelayCancelGC.cfg](../../formal/CausalQueueField_DelayCancelGC.cfg) | 正向穷举切片 3：延迟桶成熟、到期执行与并发撤销竞态、`CMax=2` 配额守恒、丢包/重复包及 GC 后迟到重复包过滤 | `Msgs={4}`, `CancellableMsgs={4}`, `CMax=2`, `MaxBucket=1`, `MaxDrops=1`, `MaxDups=1` | `exit=0` · 173,065 / 34,974 / 21 |
| 5 | [CausalQueueField_FaultTakeover.cfg](../../formal/CausalQueueField_FaultTakeover.cfg) | 正向穷举切片 4（`-lncheck final`）：跨桶因果链下持主兼持配额节点停机或假阳性超时围栏、`FENCE`/`REJOIN_SYNC` 传递 `known_seq` 与副本作用域安全追赶 | `Msgs={1,2}`, `CrashableNodes={1}`, `CMax=1`, `MaxBucket=1`, `MaxCrashes=1` | `exit=0` · 2,584,073 / 585,327 / 44 |
| 6 | [CausalQueueField_DelayFaultTakeover.cfg](../../formal/CausalQueueField_DelayFaultTakeover.cfg) | 正向穷举切片 5（`-lncheck final`）：可撤销延迟任务持主兼持配额节点停机或假阳性超时围栏、到期前后撤销与接管竞态、`Sink` 围栏与配额重铸 | `Msgs={4}`, `CancellableMsgs={4}`, `CrashableNodes={2}`, `CMax=1`, `MaxBucket=1`, `MaxCrashes=1` | `exit=0` · 3,728,808 / 750,200 / 29 |
| 7 | [CausalQueueField_CrashRebootFence.cfg](../../formal/CausalQueueField_CrashRebootFence.cfg) | 正向穷举切片 6（`-lncheck final`）：崩溃重启恢复（`CrashNode -> RebootNode -> AbortOrphanedExec -> SinkHeal`）、全路径 `Sink` 代际围栏与重启追赶 | `Msgs={4}`, `CancellableMsgs={4}`, `CrashableNodes={2}`, `CMax=1`, `MaxBucket=0`, `MaxCrashes=1`, `MaxReboots=1` | `exit=0` · 1,664,639 / 355,005 / 28 |
| 8 | [CausalQueueField_PermitTurnDedup.cfg](../../formal/CausalQueueField_PermitTurnDedup.cfg) | 正向穷举切片 7（`-lncheck final`）：单消息（`Msgs={4}`）下 `CMax=2` 接收端 `rx_permit_turn` 去重（重复 `NEED_PERMIT`/迟到 `PROBE` 不重燃 `obs_ready` 或额外排空配额）、假阳性围栏与 GC | `Msgs={4}`, `CrashableNodes={1}`, `CMax=2`, `InitPermitNode=1`, `MaxBucket=1`, `MaxDups=1` | `exit=0` · 699,703 / 143,057 / 28 |
| 9 | [CausalQueueField_ProviderRebootDedup.cfg](../../formal/CausalQueueField_ProviderRebootDedup.cfg) | 正向穷举切片 8（`-lncheck final`）：单消息（`Msgs={4}`）提供方同代崩溃重启（`CrashNode -> RebootNode -> SinkHeal`）叠加重复包（`MaxDups=1`）下的代际持久轮次水位保持 | `Msgs={4}`, `CrashableNodes={1}`, `CMax=2`, `InitPermitNode=1`, `MaxBucket=0`, `MaxInFlight=3`, `MaxDups=1`, `MaxCrashes=1`, `MaxReboots=1` | `exit=0` · 555,662 / 131,178 / 26 |
| 10 | [CausalQueueField_PermitSurplusHysteresis.cfg](../../formal/CausalQueueField_PermitSurplusHysteresis.cfg) | 正向穷举切片 9（`-lncheck final`）：双所有者竞争下配额余量/工作量让渡迟滞（`PermitYieldQuantum=1`），防止派发前往返乒乓（`PermitPingPongInv`） | `Msgs={1,4}`, `CMax=2`, `InitPermitNode=3`, `PermitYieldQuantum=1`, `EnableFaults=FALSE` | `exit=0` · 73,183 / 21,552 / 38 |
| 11 | [CausalQueueField_ObserverRecoverySync.cfg](../../formal/CausalQueueField_ObserverRecoverySync.cfg) | 正向穷举切片 10（`-lncheck final`）：冷启副本观察者通过点对点 `RECOVERY_SYNC_REQ`/`SNAP` 恢复，不依赖先发生超时围栏（`ObserverWriteGuardInv`、`ReplicaGCInv`） | `Msgs={1}`, `CrashableNodes={2}`, `ColdRestartNodes={2}`, `CMax=1`, `MaxCrashes=1`, `MaxReboots=1` | `exit=0` · 268,055 / 61,049 / 27 |
| 12 | [CausalQueueField_Neg_NoGCWatermark.cfg](../../formal/CausalQueueField_Neg_NoGCWatermark.cfg) | 单开关负对照 1：基于切片 3 仅翻转 `EnableSafeGC = FALSE` | 关闭 `gc_watermark` 入口拦截 | `exit=12` · 25,180 / 7,729 / 10 · `NoZombieResurrectionInv` |
| 13 | [CausalQueueField_Neg_NoCausalBarrier.cfg](../../formal/CausalQueueField_Neg_NoCausalBarrier.cfg) | 单开关负对照 2：基于切片 1 仅翻转 `EnableCausalBarrier = FALSE` | 关闭执行路径前驱因果屏障 | `exit=12` · 3 / 3 / 2 · `CausalOrderInv` |
| 14 | [CausalQueueField_Neg_NoCancelBarrier.cfg](../../formal/CausalQueueField_Neg_NoCancelBarrier.cfg) | 单开关负对照 3：基于切片 2 仅翻转 `EnableCancelBarrier = FALSE` | 关闭撤销结算路径前驱因果屏障 | `exit=12` · 18 / 15 / 3 · `CausalOrderInv` |
| 15 | [CausalQueueField_Neg_NoTakeover.cfg](../../formal/CausalQueueField_Neg_NoTakeover.cfg) | 单开关负对照 4：基于切片 4 仅翻转 `EnableTakeover = FALSE` | 关闭超时围栏接管与配额重铸 | `exit=11` · 156 / 84 / 5 · `Deadlock` |
| 16 | [CausalQueueField_Neg_NoPermitConservation.cfg](../../formal/CausalQueueField_Neg_NoPermitConservation.cfg) | 单开关负对照 5：基于切片 1 仅翻转 `EnablePermitConservation = FALSE` | 关闭下游并发配额守恒约束 | `exit=12` · 8 / 7 / 3 · `DownstreamBoundInv` |
| 17 | [CausalQueueField_Neg_NoPermitTurnDedup.cfg](../../formal/CausalQueueField_Neg_NoPermitTurnDedup.cfg) | 单开关负对照 6：基于切片 7 仅翻转 `EnablePermitTurnDedup = FALSE` | 关闭接收端 `rx_permit_turn` 轮次去重 | `exit=12` · 404 / 206 / 6 · `PermitTurnDedupInv` |
| 18 | [CausalQueueField_Neg_NoStartExecGuard.cfg](../../formal/CausalQueueField_Neg_NoStartExecGuard.cfg) | 单开关负对照 7：基于切片 3 仅翻转 `EnableStartExecGuard = FALSE` | 关闭 `StartExec` 终态与在途互斥准入守卫 | `exit=12` · 103 / 64 / 4 · `SinkActivePendingInv` |
| 19 | [CausalQueueField_Neg_NoPermitHysteresis.cfg](../../formal/CausalQueueField_Neg_NoPermitHysteresis.cfg) | 单开关负对照 8：基于切片 9 仅翻转 `EnablePermitHysteresis = FALSE` | 关闭配额余量/工作量让渡迟滞 | `exit=12` · 8,926 / 3,610 / 16 · `PermitPingPongInv` |
| 20 | [CausalQueueField_Neg_NoObserverGuard.cfg](../../formal/CausalQueueField_Neg_NoObserverGuard.cfg) | 单开关负对照 9：基于切片 10 仅翻转 `EnableObserverGuard = FALSE` | 关闭冷启观察者写入与回收守卫 | `exit=12` · 127 / 58 / 5 · `ReplicaGCInv` |
| 21 | [CausalQueueField_CombinedSim.cfg](../../formal/CausalQueueField_CombinedSim.cfg) | 有界深度多故障随机轨迹抽样 A：故障目标节点 1（`-workers 5 -depth 100 -simulate num=5000`） | `Msgs={1,2,3,4}`, `CancellableMsgs={2,4}`, `CrashableNodes={1}`, `CMax=2`, `MaxBucket=1`, `MaxDrops=2`, `MaxDups=2`, `MaxCrashes=1`, `MaxReboots=1` | `exit=0` · 3,545,214 / 25,000 / ≤100 · 均深 77 |
| 22 | [CausalQueueField_CombinedSim_Node2.cfg](../../formal/CausalQueueField_CombinedSim_Node2.cfg) | 有界深度多故障随机轨迹抽样 B：故障目标节点 2（`-workers 5 -depth 100 -simulate num=5000`） | `Msgs={1,2,3,4}`, `CancellableMsgs={2,4}`, `CrashableNodes={2}`, `CMax=2`, `MaxBucket=1`, `MaxDrops=2`, `MaxDups=2`, `MaxCrashes=1`, `MaxReboots=1` | `exit=0` · 3,787,442 / 25,000 / ≤100 · 均深 75 |
| 23 | [CausalQueueField_PermitTurnDedup_Sim.cfg](../../formal/CausalQueueField_PermitTurnDedup_Sim.cfg) | 有界深度跨阶段双桶配额轮次去重抽样 C：覆盖 3 消息 `NEED_PERMIT` 接力与后续桶请求（`-workers 5 -depth 100 -simulate num=5000`） | `Msgs={1,2,3}`, `CrashableNodes={2}`, `CMax=2`, `InitPermitNode=3`, `MaxBucket=1`, `MaxInFlight=5`, `MaxDups=1` | `exit=0` · 3,447,139 / 25,000 / ≤100 · 均深 75 |

**关于 `Neg_NoPermitHysteresis` 与 `Neg_NoObserverGuard` 的如实披露**：
- `Neg_NoPermitHysteresis` 捕获的是首次派发前的双所有者双向往返（`exit=12`，`PermitPingPongInv`），**并非无限活锁**，因为每条有向链路的 `MaxPermitSeq` 有限。在补充敏感性运行中（去掉 `PermitPingPongInv`、`EventualBucketGC` 与 `EventualQuiescence`），转移预算耗尽后 `CMax=2`（`2,519,968 / 778,619 / 深度 50`）与 `CMax=1`（`70,230 / 24,596 / 深度 38`）均触发 `exit=11`（`Deadlock`）；对 `CMax=1` 对照附加 `-deadlock` 单独检验时序性质时，触发停顿（`Stuttering`）导致的 `AllTasksEventuallySettled` 违例（`exit=13`，`76,805 / 26,415 / 深度 46`），不同于安全违例（`exit=12`）；对应正向基线全部通过（`exit=0`）。
- `Neg_NoObserverGuard` 捕获的是未决副本提前回收（`ReplicaGCInv`），并非两份副本均丢失。
- `PermitSurplusHysteresis` 切片可见性：每个所有者至多只有一个就绪任务，因此所有工作量量子让渡均与余量分支重叠；只关量子分支不能消除派发前往返，`Neg_NoPermitHysteresis` 翻转的是合并的 `EnablePermitHysteresis` 开关。`Healthy` 切片存在可手推的纯余量路径（持有数与就绪数均为一且无在途），该路径仅量子分支允许让渡；当前记录中没有该路径的可达见证（见第四节第 8 项）。

### 3. 形式化验证捕获并闭环的关键缺陷

1. **撤销终态绕过前驱屏障（`EnableCancelBarrier`）**：将队列层非阻塞 `tombstones` 与受前驱屏障约束的汇点 `Cancelled` 结算解耦，由 [CausalQueueField_Neg_NoCancelBarrier.cfg](../../formal/CausalQueueField_Neg_NoCancelBarrier.cfg) 锁定。
2. **跨桶物理回收叠加围栏接管丢失因果游标**：在 `FENCE`、`FENCE_ACK` 与 `REJOIN_SYNC` 报文携带 `kseq` 按分量取 $\max$，消除桶 0 GC + 节点 1 围栏后的桶 1 后继死锁（切片 2 与切片 4）。
3. **$`k < N`$ 下非副本 `REJOIN_SYNC` 水位误删未决分片**：限定仅接受 `src \in MsgReplicas(m)` 的水位确认并新增 `UnsettledReplicaDurabilityInv`。
4. **汇点 `StartExec` 准入竞态（`EnableStartExecGuard`、`SinkActivePendingInv`）**：在 `StartExec`/`FinishExec`/`SuppressCancelled`/`IssueCancel` 统一强制校验 `sink_state[m] = "Pending"`、无同消息 `sink_active` 与有效代际围栏，由 [CausalQueueField_Neg_NoStartExecGuard.cfg](../../formal/CausalQueueField_Neg_NoStartExecGuard.cfg) 锁定。
5. **在途 `PERMIT` 乱序清零新轮次 `obs_ready` 活锁**：由纯本地单调 `LocalPermitTurn(i)` 与同向 `pending_permit` 串行守卫闭环。
6. **`SETTLE` 超车 `HANDOFF_ACK` 引发幽灵重认领死锁**：由 [CausalQueueField_CombinedSim_Node2.cfg](../../formal/CausalQueueField_CombinedSim_Node2.cfg) 捕获；通过收到 `SETTLE` 时同步清理 `pending_handoff`、全部 5 处回收/自愈分支校验 `settled_msgs`/`gc_watermark` 并强化 `StrictOwnershipConservationInv` 闭环。
7. **重复 `NEED_PERMIT`/迟到 `PROBE`、提供方同代重启及 `PERMIT_ACK(ready=FALSE)` 饿死（`EnablePermitTurnDedup`、`PermitTurnDedupInv`）**：通过将 `(obs_ready, rx_permit_turn, last_permit_turn)` 设为同代持久态、实施 `PERMIT_ACK` 三分支规则（`ready=FALSE` 仅清 `obs_ready` 不推进 `rx_permit_turn`）闭环，并由 [CausalQueueField_Neg_NoPermitTurnDedup.cfg](../../formal/CausalQueueField_Neg_NoPermitTurnDedup.cfg)、切片 7–8 与抽样 C 锁定验证。

---

## 四、前置假设、适用边界与模型–原型一致性

以下边界为本协议成立的前置条件，也是本 v0.1 TLA+ 规约与配套 C++20 原型差异的唯一权威说明：

1. **不提供跨独立实体的全局严格全序或跨实体原子互斥事务**：顺序仅在单个 `entity_id` 内成立；全局跨实体全序或多实体原子事务须使用中心定序器或同步共识日志。
2. **强依赖线性一致下游仲裁汇点（Linearizable `Sink`）**：队列层无锁流转与自动超时接管要求汇点原子执行代际围栏与 `Pending -> Executed | Cancelled` CAS；裸外部副作用接口在超时接管边界仅能退化为至少一次（At-Least-Once）。
3. **副本持久性、传播前物理边界与防退化约束**：未决持久性要求每个 $R(m)$ 内满足 `simultaneous_crashes + permanent_false_fences < k`。`Init` 从**两份副本已存在**开始；发包/回执前本地刷盘仅保护本地恢复，**存储层不设跨副本写入法定人数门禁**（传播前唯一副本连同节点一并丢失属于明确披露的物理边界）。故障接管保持无主、对称，不引入选主或协调器补丁。节点临时离线、丢包或网络分区只影响本地可观测视图；单调吸收（$\sqcup$）与累计通量保持全局不变式，并在连通恢复后自愈，不依赖写法定人数或提前核销在途状态。
4. **时间桶分辨率与跨节点物理时钟偏斜**：所有权与配额守恒本身不依赖物理时钟，但延迟时间桶（$`b \ge 1`$）封口成熟依赖粗粒度桶宽 $\Delta t$，要求跨节点时钟偏斜小于封口安全裕度（配合单调时钟与拒绝写入 `b <= mature_bucket`）。
5. **空间复杂度、实体退役条件与单实体串行吞吐上限**：在线性一致汇点处，回收下界与每个保留桶的围栏各占 $O(1)$（按 `gc_watermark` 剪枝后与保留桶数成正比），仲裁不依赖无界终态历史。实体游标对未退役实体占 $O(|E_{\text{active}}|)$，相对整桶 GC 视界为 $+\infty$；内存汇点在显式退役前保留已见实体前缀，不能仅靠整桶回收限制实体规模（状态场退役须同时满足显式关闭、TTL 已过、无未决工作且 `settled_seq >= known_seq`，仅空闲不足以退役）。若无墓碑退役遇到同一实体标识可被任意迟到重放复用，则无法区分已遗忘实体与从未见过的实体；因此安全遗忘须依托显式的不复用/新分叉契约（已关闭实体分叉永不复用；同一逻辑实体的新工作开启新的分叉/实体代际），并配合本地视界/代际对迟到重放包的拒绝，无需全局协调，也不保留无界墓碑。同 `entity_id` 吞吐上限为 $1 / L_{\text{sink}}$，热点须拆分为子实体键。
6. **入口序号连续闭合与单跳移交范围**：规约假设每实体序号从 `0` 起连续前驱闭合；归档恢复存量实体前须先在汇点与副本持久对齐 `base_seq[e]`。v0.1 分片移交仅验证基于静态初始桶 0 计数的单跳移交（`handoff_ver \in {0,1}`）。
7. **本仓库交付边界与配套 C++20 原型（`causal-fields/field-engine`）差异**：
   - **本仓库（`causal-queue-field`）** 仅交付协议级 TLA+ 规约、22 个 `.cfg`、官方 `SANY2`/`TLC2` 验证记录与理论说明，不包含生产级存储引擎、网络传输层或本地原子 Outbox 代码。有界 v0.1 模型采用单一全局 `sink_gen \in {0,1}`、`Cardinality(CrashableNodes) <= 1`、接管等待全汇点排空 `sink_active = {}`（被误围栏存活节点停留在退位态）、基于本地副本结清与回执的 GC，以及按节点累计完成量（`PermitYieldQuantum=1`）。
   - **配套原型（[causal-fields/field-engine](https://github.com/causal-fields/field-engine)）** 是独立 C++20 运行原型，提供第 4 级运行证据（单元测试、Sanitizer 与单机多进程 POSIX UDP 故障注入）；本仓库中的第 3 级仅指有界 `TLC2 -simulate` 抽样。**本 TLA+ 模型与 `field-engine` 之间没有机器检验的精化证明**。具体差异如下：
     - *无主按桶代际与按槽围栏*：`field-engine` 用按桶无主竞争 `epoch_gen = (round << 16) | owner_node_id` 与按槽独立认领 `slot_gen` 取代全局 `sink_gen \in {0,1}` 与全汇点排空，认领仅等待受影响槽位排空。
     - *配额迟滞与流转重放*：`field-engine` 比较已确认空闲槽数与就绪工作，按槽而非按节点累计完成量（默认工作量 `2`），并重放持久化配额流转记录以恢复已服务的请求方轮次，不重建全局代际。
     - *GC 前沿、日常传输与热键合并扩展*：`field-engine` 的连续回收水位等待全体未围栏成员（慢节点可使回收停顿、留存空间增长，但不构成写入门禁；超时围栏可解除该依赖，剩余成员仍须闭合前缀）；日常同步采用紧凑前沿心跳与按需数据块拉取；实现了本地分段 WAL（刷盘先于发包）与 POSIX UDP 传输；并支持 `SupersededByCoalesce` 见证（同键不同序号的更高已提交版本允许封口前结算，但仍须通过前驱屏障与汇点仲裁；该工程扩展未在 TLA+ 中建模）。
8. **有界切片范围与验证边界限制**：有界 `TLC2` 检查只覆盖有限配置切片：v0.1 模型仅允许单次全局代际切换（$\text{gen} \in \{0,1\}$）与单一故障候选；不同模型或投影之间生成/去重/最大深度状态统计一致，仅表示统计数值一致，不等同于严格状态图同构、逐边等价或对任何原型的精化证明；弱公平（`WF_vars`）作用于整体推进动作，在持续补充的异构需求下不能为每个申请方限定等待时间。冷启切片（`ObserverRecoverySync`）不含丢包、重复或可撤销消息，未验证在途权利恢复、传播前丢失、连续故障或热键合并。配额迟滞切片（`PermitSurplusHysteresis`）中每个所有者至多只有一个就绪任务，因此所有工作量量子让渡均与余量分支重叠，只关量子分支不能消除派发前往返；该切片锁定的是合并的 `EnablePermitHysteresis` 开关，不代表两个分支各自独立覆盖，也不给出一般饥饿上界。`Healthy` 切片存在可手推的纯余量路径：持有数与就绪数均为一且无在途，此时仅量子分支允许让渡；当前记录中没有该路径的可达见证。
