[English](README.md) | **简体中文**

# Causal Queue & Delay Field（因果队列与延迟调度场 v0.1）

面向异步网络的分布式因果队列与可撤销时间桶延迟调度协议的形式化规约、代数边界推导与官方 Java `SANY2` / `TLC2` 模型检验记录。本仓库遵守 [AGENTS.md](docs/zh-CN/AGENTS.md) 规范，保持领域无关（Domain-Agnostic）术语并显式区分各类证据等级。

## 协议机制概览

完整公理定义、共同及切片专属不变式、权威 23 项验证矩阵与模型–原型一致性边界见 **[AXIOMS.md](docs/zh-CN/AXIOMS.md)**；底层代数归约条件、四层正交因果拆分与不适用反例见 **[THEORY.md](docs/zh-CN/THEORY.md)**：

1. **公理一（无主 $k$ 副本不可变落盘与副本作用域安全追赶）**：在 $N = 3, k = 2$ 下基于鸽笼原理容忍单副本集 $R(m)$ 内 $f = k - 1 = 1$ 个同时崩溃或永久假阳性围栏节点（`UnsettledReplicaDurabilityInv`；v0.1 单纪元 $`\text{gen} \in \{0,1\}`$ 模型将全局候选集限定为 `|CrashableNodes| <= 1`）。追赶同步严格限于副本作用域，防止非副本水位误删未决载荷。`Init` 从两份副本已存在开始；发包/回执前本地刷盘仅保护本地恢复，存储层不设跨副本写法定人数门禁（传播前唯一副本连同节点一并丢失属于明确披露的物理边界）。
2. **公理二（单实体因果偏序与双路径前驱屏障）**：在同实体序号从 $1$ 连续前驱闭合的前提下，同实体任务在下游执行与撤销终态结算双路径严格有序（`CausalOrderInv`），不同实体完全可交换并发；活跃实体游标 `known_seq` 跨越整桶 GC 保留，并随围栏与追赶报文传播。
3. **公理三（双守恒场与线性一致汇点代际围栏仲裁）**：
   - **场 A（质量为 $1$ 的分片所有权场）**：基于离散积压差门槛（$`\ge 2`$）异步单跳移交分片所有权（`StrictOwnershipConservationInv`）。零预言机探测触发代际围栏接管，并由**线性一致下游 `Sink`** 强制执行在途互斥准入（`SinkActivePendingInv`）与条件原子终态转移（`Pending -> Executed | Cancelled`，`MonotoneSinkLatticeInv`）。
   - **场 B（代际 $C_{\max}$ 并发配额场）**：`StrictPermitConservationInv` 精确守恒空闲、在途与活跃配额。提供方在观测到对端需求且持有空闲配额（`local_permit > node_inflight`）时，仅在余量 $L_i > R_i$ 或竞争下完成工作量 $Q \ge 1$ 后让渡（`EnablePermitHysteresis`），并配合跨同代重启保留的接收端轮次去重（`PermitTurnDedupInv`）。
4. **公理四（单调墓碑、整桶物理回收与冷启观察者恢复）**：撤销意图以集合并 $\cup$ 立即落盘，终态结算则须等待桶封口（`mature_bucket`，有界时钟偏斜）与前驱结清（`ZeroFaultCancelSuppressionInv`）。封口且对端确认后，整桶 GC 将载荷与墓碑压缩为单节点 $O(1)$ 的 `gc_watermark`（`NoZombieResurrectionInv`），未退役实体游标保持 $O(|E_{\text{active}}|)$，仲裁不依赖无界终态历史。冷启节点进入 `ColdStartObserver`（禁止写入与回收），通过点对点 `RECOVERY_SYNC_REQ` / `RECOVERY_SYNC_SNAP` 恢复，不依赖先发生超时围栏。本有界 TLA+ 模型与配套 C++20 原型的具体差异见 [AXIOMS.md](docs/zh-CN/AXIOMS.md) 第四节。

## 证据等级与边界说明

| 证据等级 | 覆盖范围 | 当前验证状态与边界 |
|---|---|---|
| **第 1 级：数学与代数推导** | 代数并半格与固定视界投影 $\pi_W$ 律 | 充要条件见 [THEORY.md](docs/zh-CN/THEORY.md)；未做模型检验。 |
| **第 2 级：有界形式化穷举验证**（本仓库） | $N=3, k=2, f=1$、单次代际切换 $\text{gen} \in \{0,1\}$、`Cardinality(CrashableNodes) <= 1`、纯 `WF_vars`、零外部 `CONSTRAINT` 剪枝 | 官方 Java `SANY2` + `TLC2`（`-lncheck final`）：**10 个正向穷举切片**（共生成 `10,338,184` / 去重 `2,255,376` 状态，`exit=0`）+ **9 个单布尔开关翻转负对照**均自动复现预期反例。权威 23 项矩阵与 `Neg_NoPermitHysteresis` 敏感性说明见 [AXIOMS.md](docs/zh-CN/AXIOMS.md) 第三节第 2 小节，原始记录见 [results/tlc_verification.txt](results/tlc_verification.txt)。 |
| **第 3 级：有界深度随机轨迹抽样**（本仓库） | 全 4 消息多故障联合模型（`CMax=2`、跨桶因果链、双可撤销任务、丢包/重复包/崩溃重启）与 3 消息双桶 `NEED_PERMIT` 轮次去重 | 官方 `TLC2 -workers 5 -depth 100 -simulate num=5000`：**3 组配置**、共 **75,000 条轨迹**（`depth <= 100`，共校验 `10,779,795` 状态，零违例；不宣称每条轨迹均抵达终态静默）。详见 [AXIOMS.md](docs/zh-CN/AXIOMS.md) 第三节第 2 小节与 [results/tlc_verification.txt](results/tlc_verification.txt)。 |
| **第 4 级：配套运行原型**（外部仓库） | C++20 队列/场引擎原型与独立资源配额守恒场原型 | [causal-fields/field-engine](https://github.com/causal-fields/field-engine)（单元测试、Sanitizer 与单机多进程 POSIX UDP 故障注入；**本 TLA+ 模型与该实现之间没有机器检验的精化证明**）与 [causal-fields/conservation-field](https://github.com/causal-fields/conservation-field)（独立配额场子系统；跨系统衔接需本地原子 Outbox 或共享 WAL）。 |

**未验证的理论扩展与待实现工程项（位于第 1–4 级之外）**：本仓库不包含生产级磁盘存储或网络传输代码；[THEORY.md](docs/zh-CN/THEORY.md) 第二节基底 4 与第四节第 2 小节讨论的 `Keyed ConsumedSet` 封口标量化、不相交区间统计半环归约及窗口待定终局决胜函数仅陈述代数前置条件，尚未编写 TLA+ 规约或工程代码。

**边界说明**：节点临时离线、丢包或网络分区只影响本地可观测视图；单调吸收与累计通量保持全局不变式，并在恢复后自愈，不依赖写法定人数，也不提前核销在途状态。安全遗忘实体须依托显式的不复用/新分叉契约，配合本地视界/代际对迟到重放的拒绝（零全局协调、零无界墓碑）。有限切片限制、`PermitSurplusHysteresis` 中让渡分支重叠、弱公平与饥饿边界，以及统计一致不等同于状态图同构或精化证明，见 [AXIOMS.md](docs/zh-CN/AXIOMS.md) 第四节。

## 仓库结构

- [AGENTS.md](docs/zh-CN/AGENTS.md)：仓库工程规范、文档诚实边界、领域无关术语、证据等级与隐私/防退化红线。
- [AXIOMS.md](docs/zh-CN/AXIOMS.md)：四条核心公理、共同及切片专属不变式（含条件门控说明）与三项活性性质、权威 23 项 `SANY2` / `TLC2` 验证矩阵及模型–原型一致性边界。
- [THEORY.md](docs/zh-CN/THEORY.md)：底层代数构造基底、单调并半格与互斥终态仲裁边界、四层正交因果拆分、不适用反例与领域无关接入契约。
- [formal/CausalQueueField.tla](formal/CausalQueueField.tla)：协议级 TLA+ 规约（零预言机、零外部 `CONSTRAINT`、纯 `WF_vars`）。
- [formal/](formal/)：22 个模型检验 `.cfg` 配置文件（10 个正向穷举切片 + 9 个单开关负对照 + 3 个有界深度随机轨迹抽样配置）。
- [results/tlc_verification.txt](results/tlc_verification.txt)：官方 Java `SANY2` 与 `TLC2` 全部 23 项验证的脱敏原始记录与退出码（含补充迟滞敏感性运行）。
- [README.md](README.md) 与 [docs/zh-CN/](docs/zh-CN/)：本说明的英文原文，以及 [AGENTS.md](docs/zh-CN/AGENTS.md)、[AXIOMS.md](docs/zh-CN/AXIOMS.md) 与 [THEORY.md](docs/zh-CN/THEORY.md) 的简体中文译本。

## 复现实验（官方 Java SANY2 / TLC2）

准备 [results/tlc_verification.txt](results/tlc_verification.txt) 中按 SHA-256 标识的官方 `tla2tools.jar`，在仓库根目录下执行。`-lncheck final` 在广度优先搜索结束后检查活性；负对照预期非零退出，请逐条执行（抽样状态数可能变化）。

```sh
java -cp tla2tools.jar tla2sany.SANY formal/CausalQueueField.tla

# 正向穷举切片（10）
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 3 -config formal/CausalQueueField_Healthy.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 3 -config formal/CausalQueueField_CrossBucketCancel.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 3 -config formal/CausalQueueField_DelayCancelGC.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 3 -config formal/CausalQueueField_FaultTakeover.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 3 -config formal/CausalQueueField_DelayFaultTakeover.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 3 -config formal/CausalQueueField_CrashRebootFence.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 3 -config formal/CausalQueueField_PermitTurnDedup.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 3 -config formal/CausalQueueField_ProviderRebootDedup.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 3 -config formal/CausalQueueField_PermitSurplusHysteresis.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 3 -config formal/CausalQueueField_ObserverRecoverySync.cfg formal/CausalQueueField.tla

# 单开关负对照（9）
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 1 -config formal/CausalQueueField_Neg_NoGCWatermark.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 1 -config formal/CausalQueueField_Neg_NoCausalBarrier.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 1 -config formal/CausalQueueField_Neg_NoCancelBarrier.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 1 -config formal/CausalQueueField_Neg_NoTakeover.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 1 -config formal/CausalQueueField_Neg_NoPermitConservation.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 1 -config formal/CausalQueueField_Neg_NoPermitTurnDedup.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 1 -config formal/CausalQueueField_Neg_NoStartExecGuard.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 1 -config formal/CausalQueueField_Neg_NoPermitHysteresis.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 1 -config formal/CausalQueueField_Neg_NoObserverGuard.cfg formal/CausalQueueField.tla

# 有界深度随机抽样（3）
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -workers 5 -depth 100 -simulate num=5000 -config formal/CausalQueueField_CombinedSim.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -workers 5 -depth 100 -simulate num=5000 -config formal/CausalQueueField_CombinedSim_Node2.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -workers 5 -depth 100 -simulate num=5000 -config formal/CausalQueueField_PermitTurnDedup_Sim.cfg formal/CausalQueueField.tla
```
