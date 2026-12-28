[English](README.md) | **简体中文**

# Causal Queue & Delay Field（因果队列与延迟调度场 v0.1）

面向异步网络的分布式因果队列与可撤销时间桶延迟调度协议的形式化规约、代数边界推导与官方 Java `SANY2` / `TLC2` 模型检验记录。本仓库遵守 [AGENTS.md](docs/zh-CN/AGENTS.md) 工程与文档规范，保持领域无关（Domain-Agnostic）术语并显式区分各类验证证据等级。

## 协议机制概览

完整公理定义、十二项安全不变式、模型检验缺陷复盘与前置假设见 **[AXIOMS.md](docs/zh-CN/AXIOMS.md)**；底层代数归约充要条件、四层正交因果边界与不适用反例见 **[THEORY.md](docs/zh-CN/THEORY.md)**：

1. **公理一（无主 $k$ 副本不可变落盘与副本作用域安全追赶）**：在 $N = 3, k = 2$ 拓扑下基于鸽笼原理容忍单副本集 $R(m)$ 内同时崩溃与永久假阳性围栏总数严格小于 $k$（即 $f = k - 1 = 1$，`UnsettledReplicaDurabilityInv`；v0.1 单纪元 $`\text{gen} \in \{0,1\}`$ 形式化模型进一步限定全局故障/探测候选集 `|CrashableNodes| <= 1`，多候选节点连续容错需扩展至多纪元接管），追赶同步严格限制在副本作用域内，防止非副本桶水位误删未决载荷（工程实现须满足本地刷盘先于发包/回执）。
2. **公理二（单实体因果偏序与双路径前驱屏障）**：在同实体序号从 $1$ 连续前驱闭合的前提下，按 $`(\text{entity\_id}, \text{seq})`$ 保证同实体内任务严格按因果顺序完成下游执行或撤销终态结算（`CausalOrderInv`），不同实体之间完全可交换并发；跨桶回收后通过围栏与追赶报文传递活跃实体结算游标 `known_seq`。
3. **公理三（双守恒场与线性一致汇点代际围栏仲裁）**：
   - **场 A（质量为 $1$ 的分片所有权场）**：基于离散积压差门槛（$`\ge 2`$）异步移交单分片所有权（`StrictOwnershipConservationInv`，v0.1 规约验证基于初始桶 $0$ 积压估计的单跳移交）；节点失联时通过零预言机探测触发代际围栏接管，并依赖**共享的线性一致下游仲裁汇点（Linearizable `Sink`）**执行带代际围栏与在途 `Pending` 互斥准入校验（`SinkActivePendingInv`）的条件原子终态转移（`Pending -> Executed | Cancelled`），保证互斥终态不可回退且下游副作用至多执行一次（`MonotoneSinkLatticeInv`）。
   - **场 B（代际作用域下游并发配额场）**：有效代际内的本地闲置配额、在途配额与下游活跃执行数严格守恒（`StrictPermitConservationInv`），通过发送端本地轮次戳 `LocalPermitTurn` 与接收端**代际作用域持久轮次去重水位** `rx_permit_turn`（同代崩溃重启保留、跨代或围栏重置，`PermitTurnDedupInv`）抑制乱序/重复配额请求误排空且不饿死后续时间桶请求，在任意丢包、重传、节点故障与集中到期流量下恒满足 $`|\text{sink\_active}| \le C_{\max}`$（`DownstreamBoundInv`）。
4. **公理四（队列层单调撤销墓碑与整桶物理回收）**：统一即时桶（$`b = 0`$）与延迟桶（$`b \ge 1`$，工程实现需满足跨节点有界时钟偏斜约束），支持到期前零副作用静默撤销（`ZeroFaultCancelSuppressionInv`）；桶内副本分片结清并完成存活对端同步后整桶物理摘除，由单节点 $O(1)$ 桶回收水位 `gc_watermark` 阻止已摘除桶的分片或墓碑重入（`NoZombieResurrectionInv`；未围栏对端的迟到 `SETTLE` 仍幂等清理匹配在途移交并合并 `known_seq` 并回复 `SETTLE_ACK`，已围栏对端的入站增量报文则走围栏分支回复 `REJOIN_SYNC`），同时保留 $O(|E_{\text{active}}|)$ 活跃实体因果游标支撑跨桶后继校验。

## 证据等级与边界说明

| 证据类别 | 覆盖范围 | 当前验证状态与边界 |
|---|---|---|
| **有界形式化穷举验证**（本仓库） | 无主 $k=2$ 副本持久性（$`N=3, f=1`$）、单实体执行与撤销双路径因果屏障、分片所有权单跳 `+2` 迟滞流转与质量守恒、零预言机代际围栏接管 + 线性一致 `Sink` 在途互斥准入与条件原子终态仲裁（`SinkActivePendingInv`、`MonotoneSinkLatticeInv`）、代际 $C_{\max}$ 并发配额精确守恒与代际持久接收端轮次去重（`rx_permit_turn`、`PermitTurnDedupInv`）、单调墓碑与副本作用域整桶回收及跨桶游标传递 | 官方 Java `SANY2` 静态校验 + `TLC2` **8 个正向穷举切片** + **7 个单布尔开关翻转负对照**全部通过（限定有界参数 $N=3, k=2, f=1$、单纪元 $`\text{gen} \in \{0,1\}`$ 及单候选节点上界 `ASSUME Cardinality(CrashableNodes) <= 1`；其中切片 7 与切片 8 为 `Msgs={4}` 单消息配额轮次去重与提供方同代重启穷举切片，部分不变式带显式开关/前置谓词门控；见 [AXIOMS.md](docs/zh-CN/AXIOMS.md)、[formal/CausalQueueField.tla](formal/CausalQueueField.tla) 与 [results/tlc_verification.txt](results/tlc_verification.txt)） |
| **有界深度随机轨迹抽样**（本仓库） | 全 4 条消息、跨桶因果链、双可撤销任务、双并发配额（$`C_{\max}=2`$）与网络丢包/重复包/节点崩溃重启同时开启的联合模型，以及 3 条消息跨阶段 `PERMIT_ACK(ready=TRUE)` 双桶配额轮次去重模型 | 官方 `TLC2 -workers 5 -depth 100 -simulate num=5000` 三组共 **75,000 条有界深度随机轨迹**（`depth <= 100`，不宣称每条抽样轨迹均抵达终态静默，共校验 `10,734,052` 个状态）挂载全部 12 项安全不变式与 3 项时序性质零违例通过（见 [formal/CausalQueueField_CombinedSim.cfg](formal/CausalQueueField_CombinedSim.cfg)、[formal/CausalQueueField_CombinedSim_Node2.cfg](formal/CausalQueueField_CombinedSim_Node2.cfg)、[formal/CausalQueueField_PermitTurnDedup_Sim.cfg](formal/CausalQueueField_PermitTurnDedup_Sim.cfg) 与 [results/tlc_verification.txt](results/tlc_verification.txt)） |
| **关联仓库独立验证与原型实测** | 标量与多维向量资源配额守恒场（有向边单调通量连续性方程、零全局时钟回波阻尼、无锁反饥饿与环形死锁收敛）、本地真盘刷盘 WAL 与鉴权 UDP 传输原型、两阶段坏盘冻结核销 | 独立实现并验证于关联仓库 `causal-fields/conservation-field`（与本仓库队列协议分属两个独立子系统，工程衔接需本地原子 Outbox 或共享 WAL） |
| **未验证的理论探讨与待实现工程项** | 本仓库的生产级磁盘存储引擎与网络传输代码，以及 [THEORY.md](docs/zh-CN/THEORY.md) 中讨论的键控已消费请求集（`Keyed ConsumedSet`）封口标量化、不相交区间统计半环归约与窗口待定终局决胜函数 | 仅陈述代数前置充要条件与工程设计边界，**尚未在本仓库编写 TLA+ 规约或工程代码** |

## 仓库结构

- [AGENTS.md](docs/zh-CN/AGENTS.md)：仓库工程、文档诚实边界、领域无关术语、证据等级与隐私安全规范。
- [AXIOMS.md](docs/zh-CN/AXIOMS.md)：四条核心公理、十二项安全不变式（含开关/前置谓词门控说明）与三项活性性质、19 项 `SANY2` / `TLC2` 验证矩阵及适用限制。
- [THEORY.md](docs/zh-CN/THEORY.md)：底层代数构造基底、单调并半格与互斥终态仲裁边界、四层正交因果拆分、不适用反例与领域无关接入契约。
- [formal/CausalQueueField.tla](formal/CausalQueueField.tla)：零预言机、零外部 `CONSTRAINT`、纯弱公平（`WF_vars`）的协议级 TLA+ 规约。
- [formal/](formal/)：18 个模型检验配置文件（8 个正向穷举切片 + 7 个单布尔开关翻转负对照 + 3 个有界深度随机轨迹抽样）。
- [results/tlc_verification.txt](results/tlc_verification.txt)：官方 Java `SANY2` 与 `TLC2` 全部 19 项验证的脱敏原始记录与退出码。

## 复现实验（官方 Java SANY2 / TLC2）

准备标准 `tla2tools.jar` 后，在仓库根目录下执行：

```bash
# 1. SANY2 静态语法、语义与 Lint 校验
java -cp tla2tools.jar tla2sany.SANY formal/CausalQueueField.tla

# 2-9. 八个正向穷举切片（均应输出：Model checking completed. No error has been found.）
java -XX:+UseParallelGC -Xmx8g -cp tla2tools.jar tlc2.TLC -cleanup -workers 5 -config formal/CausalQueueField_Healthy.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx8g -cp tla2tools.jar tlc2.TLC -cleanup -workers 5 -config formal/CausalQueueField_CrossBucketCancel.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx8g -cp tla2tools.jar tlc2.TLC -cleanup -workers 5 -config formal/CausalQueueField_DelayCancelGC.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx8g -cp tla2tools.jar tlc2.TLC -lncheck final -cleanup -workers 5 -config formal/CausalQueueField_FaultTakeover.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx8g -cp tla2tools.jar tlc2.TLC -lncheck final -cleanup -workers 5 -config formal/CausalQueueField_DelayFaultTakeover.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx8g -cp tla2tools.jar tlc2.TLC -lncheck final -cleanup -workers 5 -config formal/CausalQueueField_CrashRebootFence.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx8g -cp tla2tools.jar tlc2.TLC -lncheck final -cleanup -workers 5 -config formal/CausalQueueField_PermitTurnDedup.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx8g -cp tla2tools.jar tlc2.TLC -lncheck final -cleanup -workers 5 -config formal/CausalQueueField_ProviderRebootDedup.cfg formal/CausalQueueField.tla

# 10-16. 七个单布尔开关翻转负对照（均应触发对应安全不变式违例 exit=12 或停机死锁 exit=11）
java -XX:+UseParallelGC -Xmx8g -cp tla2tools.jar tlc2.TLC -cleanup -workers 1 -config formal/CausalQueueField_Neg_NoGCWatermark.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx8g -cp tla2tools.jar tlc2.TLC -cleanup -workers 1 -config formal/CausalQueueField_Neg_NoCausalBarrier.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx8g -cp tla2tools.jar tlc2.TLC -cleanup -workers 1 -config formal/CausalQueueField_Neg_NoCancelBarrier.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx8g -cp tla2tools.jar tlc2.TLC -cleanup -workers 1 -config formal/CausalQueueField_Neg_NoTakeover.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx8g -cp tla2tools.jar tlc2.TLC -cleanup -workers 1 -config formal/CausalQueueField_Neg_NoPermitConservation.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx8g -cp tla2tools.jar tlc2.TLC -cleanup -workers 1 -config formal/CausalQueueField_Neg_NoPermitTurnDedup.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx8g -cp tla2tools.jar tlc2.TLC -cleanup -workers 1 -config formal/CausalQueueField_Neg_NoStartExecGuard.cfg formal/CausalQueueField.tla

# 17-19. 三组有界深度随机轨迹抽样（-depth 100，每组 5 * 5000 = 25,000 条深度 <= 100 的随机轨迹，共 75,000 条）
java -XX:+UseParallelGC -Xmx8g -cp tla2tools.jar tlc2.TLC -cleanup -workers 5 -depth 100 -simulate num=5000 -config formal/CausalQueueField_CombinedSim.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx8g -cp tla2tools.jar tlc2.TLC -cleanup -workers 5 -depth 100 -simulate num=5000 -config formal/CausalQueueField_CombinedSim_Node2.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx8g -cp tla2tools.jar tlc2.TLC -cleanup -workers 5 -depth 100 -simulate num=5000 -config formal/CausalQueueField_PermitTurnDedup_Sim.cfg formal/CausalQueueField.tla
```
