**English** | [简体中文](docs/zh-CN/AXIOMS.md)

# Causal Queue & Delay Field Axioms v0.1

Formal axiomatic assumptions, protocol state-transition constraints, safety and liveness invariants, the authoritative 23-entry `SANY2` / `TLC2` verification matrix, and applicability / model–prototype consistency boundaries of **Causal Queue & Delay Field (v0.1)**. Specification: [formal/CausalQueueField.tla](formal/CausalQueueField.tla); raw logs: [results/tlc_verification.txt](results/tlc_verification.txt); algebraic reductions: [THEORY.md](THEORY.md).

---

## 1. Design Background and Protocol Goals

In asynchronous networks with drops, duplicates, reordering, and crashes, combining per-entity causal order, cancellable delay scheduling, physical history reclamation, and downstream concurrency protection faces four tensions:

1. **Single-leader write serialization**: per-partition leaders introduce election pauses and write tail-latency spikes on network jitter or failover.
2. **Global total-order coupling**: most state machines only require per-`entity_id` causal order; unrelated entities commute.
3. **Stop-the-world rebalancing and concentrated due bursts**: whole-group reassignment causes throughput jitter, while mass bucket maturation without a cluster-wide concurrency cap breaches downstream capacity $C_{\max}$.
4. **Tombstone bloat vs. cross-bucket causal reclamation**: retaining per-item deduplication/tombstone history grows monotonically with uptime, whereas naive bucket deletion breaks cross-bucket predecessor checks or deletes unsettled replicas.

Without per-partition leader election, stop-the-world rebalancing, or a cross-entity global ordering tree, this specification models four orthogonal axioms:

| Protocol dimension | Formal mechanism | Core invariants and boundaries |
|---|---|---|
| Durability & leaderless writes | **Axiom 1**: leaderless $k$-replica immutable persistence ($N=3, k=2, f=1$) + replica-scoped catch-up | `UnsettledReplicaDurabilityInv` (tolerates $f = k - 1$ failures; flush-before-send protects local recovery only; no storage-layer write quorum) |
| Local causal order | **Axiom 2**: per-entity $`(\text{entity\_id}, \text{seq})`$ dual-path (execution & cancellation) predecessor barrier | `CausalOrderInv` (unrelated entities commute; same-entity successor cannot execute or settle `Cancelled` before predecessor settles) |
| Load balancing, takeover & backpressure | **Axiom 3**: dual conservation fields (unit-mass shard ownership + per-generation $C_{\max}$ concurrency permits) + linearizable `Sink` generation-fenced CAS | `StrictOwnershipConservationInv`, `StrictPermitConservationInv`, `DownstreamBoundInv`, `PermitTurnDedupInv`, `SinkActivePendingInv`, `MonotoneSinkLatticeInv` |
| Cancellable delay buckets & reclamation | **Axiom 4**: monotonic tombstone join-semilattice + replica-scoped whole-bucket GC + cross-bucket entity cursors + cold-start observer sync | `ZeroFaultCancelSuppressionInv`, `NoZombieResurrectionInv`, `ObserverWriteGuardInv`, `ReplicaGCInv` ($O(1)$ bucket watermark + $O(\lvert E_{\text{active}} \rvert)$ entity cursors) |

---

## 2. The Four Core Axioms and Formal Invariants

### Axiom 1: Leaderless $k$-Replica Immutable Persistence and Replica-Scoped Safe Catch-Up

Let cluster nodes be $V$ ($|V| = N = 3$). Each immutable task $m$ has a deterministic replica set $R(m) \subseteq V$ ($|R(m)| = k = 2$), discrete due bucket $`b = \text{MsgBucket}(m) \in \{0, \dots, B_{\max}\}`$, and initial active owner $\text{MsgInitOwner}(m) \in R(m)$:

1. **Leaderless multi-replica persistence precondition**: Publication writes immutable payload chunks directly to `durable_chunks[i]` for $i \in R(m)$ without a single-leader sequencer. `Init` begins **after** both replicas exist; local flush-before-send protects local recovery only, and there is no storage-layer cross-replica write quorum (pre-propagation lone-copy loss is an explicit physical boundary; see §4). Ordinary reboot preserves durable data; cold restart explicitly loses local chunks, tombstones, and per-message settlement cache.
2. **Pigeonhole durability invariant (`UnsettledReplicaDurabilityInv`)**: With at most $f = k - 1$ ($f = 1$ for $N=3, k=2$) crashed or permanently false-positively fenced nodes, every unsettled task satisfies $|R(m) \setminus F| \ge 1$:

   $`\displaystyle \forall m \in \text{Msgs} : \text{sink\_state}[m] = \text{Pending} \implies \exists i \in R(m) : \text{alive}[i] \land m \in \text{durable\_chunks}[i]`$

3. **Replica-scoped catch-up constraint**: Under $k < N$, `gc_watermark[src]` certifies settlement only for shards in `src`'s replica set. A fenced or restarting node `dst` handling `REJOIN_SYNC` marks local shard $m$ settled only if $m \in \text{pkt.settled}$ or $\text{src} \in R(m) \land \text{MsgBucket}(m) \le \text{pkt.wm}$, never deleting unsettled local chunks from a non-replica watermark.

---

### Axiom 2: Per-Entity Causal Partial Order and Dual-Path Predecessor Settlement Barrier

Each message carries entity coordinates $(e, s) = (\text{MsgEntity}(m), \text{MsgSeq}(m))$, defining the strict per-entity partial order:
```math
m_1 \prec m_2 \iff \text{MsgEntity}(m_1) = \text{MsgEntity}(m_2) \land \text{MsgSeq}(m_1) < \text{MsgSeq}(m_2)
```

1. **Cross-entity commutativity**: Messages with $\text{MsgEntity}(m_1) \neq \text{MsgEntity}(m_2)$ have no protocol ordering constraint and settle concurrently on any replica.
2. **Dual-path (execution and cancellation) predecessor barrier (`CausalOrderInv`)**: A successor $(e, s)$ ($s > 1$) is gated by predecessor settlement on both execution admission (`StartExec`, `EnableCausalBarrier`) and cancellation terminal settlement (`SuppressCancelled`, `IssueCancel`, `EnableCancelBarrier`):
   - **Non-blocking queue-layer tombstone recording**: Cancellation immediately merges $`\text{tombstones}[r] \leftarrow \text{tombstones}[r] \cup \{m\}`$ and propagates `TOMB` without waiting for predecessors.
   - **Ordered sink-layer terminal settlement**: Assuming predecessor-closed contiguous sequence numbers from `0` (enforced via `ASSUME`), $(e, s)$ enters `sink_active` or transitions to `Cancelled` (advancing `sink_seq[e]`) only after $(e, s-1)$ is terminally settled (`Executed` or `Cancelled`) and $`\text{known\_seq}[i][e] \ge s - 1 \land \text{sink\_seq}[e] \ge s - 1`$:

     $`\displaystyle \forall m, m_p \in \text{Msgs} : (\text{Entity}(m) = \text{Entity}(m_p) \land \text{Seq}(m) = \text{Seq}(m_p) + 1 \land \text{sink\_state}[m_p] = \text{Pending}) \implies \text{sink\_state}[m] = \text{Pending} \land m \notin \text{ActiveExec}`$

3. **Cross-bucket causal cursor propagation**: After earlier buckets are physically removed by `WholeBucketGC`, nodes retain `known_seq[i][e]` and carry/merge `kseq` component-wise via $\max$ in `FENCE`, `FENCE_ACK`, and `REJOIN_SYNC` so later-bucket successors never lose predecessor settlement proof across crash/takeover.

---

### Axiom 3: Dual Conservation Fields and Generation-Fenced Arbitration at a Linearizable Sink

The protocol maintains two orthogonal discrete conservation fields: **Field A** (shard ownership) and **Field B** (per-generation downstream concurrency permits). For differences between the v0.1 single-epoch global-generation model and the companion prototype's per-bucket/per-slot implementation, see §4.

#### Field A: Unit-Mass Shard Ownership Field, `+2` Hysteresis Transfer, and Generation-Fenced Takeover

1. **Zero-fault single dispatch (`StrictExactlyOnceNoFault`) and ownership mass conservation (`StrictOwnershipConservationInv`)**:
   - Under `EnableFaults = FALSE`, raw queue-layer dispatch satisfies $`\text{raw\_dispatch\_count}[m] \le 1`$ without relying on downstream deduplication.
   - Over unfenced active-epoch nodes $`V_{\text{live}} = \{i \in V : i \neq \text{sink\_fenced} \land \neg\text{fenced\_self}[i]\}`$, every message obeys:

     $`\displaystyle \text{LiveOwnerMass}(m) + \text{LiveHandoffMass}(m) \le 1`$

     equaling exactly $1$ when $`\text{sink\_state}[m] = \text{Pending}`$ and all $V_{\text{live}}$ nodes share `sink_gen`. Settled shards (`settled_msgs`) must retain neither `owns` nor an active `pending_handoff`.
2. **Discrete `+2` backlog hysteresis and single-hop handoff scope**: Node $i$ atomically releases `owns[i][m]` and sends `HANDOFF` (monotonic `handoff_ver`) to replica $j \in R(m)$ only when $`\text{ActiveOwnedCount}(i) \ge \text{obs\_owned}[i][j] + 2`$, avoiding ping-pong at difference $1$ without pausing other shards. The v0.1 spec initializes `obs_owned` from static initial bucket-$0$ `InitialOwnedCount` and verifies single-hop handoff (`handoff_ver` $\in \{0,1\}$).
3. **Zero-oracle probing, generation-fenced takeover, and linearizable `Sink` CAS (`SinkActivePendingInv`, `MonotoneSinkLatticeInv`)**:
   - **Zero-oracle suspicion**: Actions never read `alive[d]`. Node $i$ arms `probe_sent[i][d]` and triggers `TimeoutFencePeer(i, d)` only when `NeedsPeerProgress(i, d)` holds for $d \in \text{CrashableNodes}$ (unacknowledged sync, unsatisfied permit need, or locally tombstoned task awaiting peer's predecessor settlement) and retransmissions/`PROBE` time out.
   - **Mutually exclusive terminal arbitration (not a join-semilattice)**: Task state at `Sink` is $`\{\text{Pending}, \text{Executed}, \text{Cancelled}\}`$. Because `Executed` and `Cancelled` are incomparable absorbing terminals with no least upper bound, terminal arbitration explicitly relies on a **shared linearizable `Sink`** enforcing generation-fenced CAS:
     - **Execution admission (`StartExec`, `EnableStartExecGuard`, `SinkActivePendingInv`)**: Requires valid fence ($`\text{node\_gen}[i] = \text{sink\_gen} \land i \neq \text{sink\_fenced}`$), predecessor barrier, $`\text{sink\_state}[m] = \text{Pending}`$, and no same-message entry in `sink_active`; admits token into `sink_active` and increments `node_inflight[i]`. If already terminal, leaves `sink_active`/`node_inflight` unchanged and returns `sink_seq[e]` for local settlement.
     - **Execution completion (`FinishExec`)**: Requires matching token $`\text{req} \in \text{sink\_active}`$ with valid token fence ($`\text{req.gen} = \text{sink\_gen} \land \text{req.node} \neq \text{sink\_fenced}`$) and $`\text{sink\_state}[m] = \text{Pending}`$; transitions to `Executed` ($1$ side effect, advances `sink_seq[e]`) and removes token.
     - **Cancellation settlement (`SuppressCancelled` / `IssueCancel`)**: Requires sealed bucket ($`\text{MsgBucket}(m) \le \text{mature\_bucket}`$), valid caller fence, $`\text{sink\_state}[m] = \text{Pending}`$, no same-message `sink_active` entry, and predecessor settled ($`\text{sink\_seq}[e] \ge \text{MsgSeq}(m) - 1`$); transitions to `Cancelled` and advances `sink_seq[e]`.
     - **Absorbing fixed point (`MonotoneSinkLatticeInv`)**: Terminal states never regress, guaranteeing at-most-once downstream side effects:

       $`\displaystyle \forall m \in \text{Msgs} : \text{sink\_effect\_count}[m] \le 1 \land (\text{sink\_state}[m] = \text{Executed} \iff \text{sink\_effect\_count}[m] = 1)`$

#### Field B: Generation-Scoped Downstream Concurrency Permit Conservation Field

1. **Exact per-generation permit conservation (`StrictPermitConservationInv`) and hard cap (`DownstreamBoundInv`)**: Over valid-generation nodes $`V_{\text{valid}} = \{i \in V : \text{node\_gen}[i] = \text{sink\_gen} \land \neg\text{fenced\_self}[i] \land i \neq \text{sink\_fenced}\}`$, idle, in-flight, and active permits are strictly conserved for constant $C_{\max} \ge 1$:

   $`\displaystyle \text{IdleGenPermitSum} + \text{InFlightGenPermitSum} + |\text{sink\_active}| = C_{\max}`$

   `StartExec` requires $`\text{local\_permit}[i] > \text{node\_inflight}[i]`$, so $`|\text{sink\_active}| \le C_{\max}`$ holds within configured fault budgets.
2. **Permit yield hysteresis (`EnablePermitHysteresis`) and generation-durable turn deduplication (`EnablePermitTurnDedup`, `PermitTurnDedupInv`)**:
   - **Surplus/quantum yield hysteresis**: With observed peer demand, an idle permit (`local_permit > node_inflight`), and no pending transfer, a provider yields on surplus $L_i > R_i$ ($L_i$: total held permits including active; $R_i$: ready non-executing tasks) or after completing work quantum $Q \ge 1$ under contention. Same-incarnation `FinishExec` increments `exec_since_grant` up to `PermitYieldQuantum` (`1` in slices; `0` disables quantum branch); a fresh grant or fence resets it, duplicates do not. Yielding records `last_permit_turn` and consumes `obs_ready`.
   - **Purely local monotonic turn stamp (`LocalPermitTurn`)**:

     $`\displaystyle \text{LocalPermitTurn}(i) = \text{node\_epoch}[i] + \sum_{k \in V} \left(\text{permit\_sent\_seq}[i][k] + \text{permit\_recv\_seq}[i][k]\right)`$

   - **Sender guard & durable receiver watermarks**: `SendNeedPermit(i, j)` requires no in-flight transfer toward `j`; `SendProbe(i, d)` requires `~HasActiveSyncTo(i, d)`; both attach `(turn, sent)`. The receiver durably retains `(obs_ready, rx_permit_turn, last_permit_turn)` across same-generation `CrashNode` and unfenced `SinkHeal`, resetting to `(FALSE, -1, -1)` **only** on generation change or fencing (`TimeoutFencePeer`, sink fence rejection, newer-gen `FENCE`, `REJOIN_SYNC`, or fenced/new-gen `SinkHeal`).
   - **Inbound `NEED_PERMIT` / `PROBE` dedup & 3-branch `PERMIT_ACK`**: Inbound same-generation unfenced `NEED_PERMIT`/`PROBE(need=TRUE)` arms `obs_ready` and updates `rx_permit_turn` only when `pkt.sent >= permit_recv_seq[dst][src] /\ pkt.turn > rx_permit_turn[dst][src]` (duplicates/stale probes still receive idempotent ACKs without re-arming `obs_ready`). Matching `PERMIT_ACK` clears `pending_permit` and `probe_sent`, then: (1) `pkt.ready /\ pkt.turn > rx_permit_turn` arms `obs_ready` and advances `rx_permit_turn`; (2) `~pkt.ready /\ pkt.turn > rx_permit_turn` clears `obs_ready` **without advancing `rx_permit_turn`** (preventing starvation of later-bucket `NEED_PERMIT` at the same post-receipt turn); (3) `pkt.turn <= rx_permit_turn` leaves both unchanged. Lost `PERMIT` recovers via `RetransmitPermit`. Safety invariant:

     $`\displaystyle \forall i, j \in V : \text{last\_permit\_turn}[i][j] \le \text{rx\_permit\_turn}[i][j] \land (\text{obs\_ready}[i][j] \implies \text{rx\_permit\_turn}[i][j] > \text{last\_permit\_turn}[i][j]) \land \text{permit\_sent\_seq}[i][j] \le \text{rx\_permit\_turn}[i][j] + 1`$

3. **Crash permit reclamation and re-minting boundary**: In v0.1, `TimeoutFencePeer` drains old-generation in-flight work (`sink_active = {}`; orphaned requests of a crashed node clear via `AbortOrphanedExec`), then advances `sink_gen` and re-mints $C_{\max}$ permits (invalidating old-generation permits).

---

### Axiom 4: Monotonic Cancellation Tombstones, Whole-Bucket GC, and Cold-Start Observer Recovery

1. **Discrete time buckets**: Monotonic buckets $`b \in \{0, \dots, B_{\max}\}`$ ($b = 0$ immediate; $b \ge 1$ delayed) advance via `AdvanceBucketClock` (`mature_bucket`), sealing writes for $b \le \text{mature\_bucket}$ under bounded cross-node clock skew.
2. **Monotonic tombstones & pre-maturity suppression (`ZeroFaultCancelSuppressionInv`)**: `tombstones[r]` merges by set union $\cup$. If tombstones reach all replicas in $R(m)$ before bucket maturation (`cancelled_pre_mature[m]`), once sealed and predecessor-ready, the owner settles via `SuppressCancelled` without consuming a permit or triggering downstream execution (`raw_dispatch_count[m] = 0`, `sink_effect_count[m] = 0`). (See §4 for the unmodeled prototype `SupersededByCoalesce` extension.)
3. **Whole-bucket physical reclamation (`WholeBucketGC`) and anti-zombie watermark (`NoZombieResurrectionInv`)**: Once bucket $b$ is sealed ($`b \le \text{mature\_bucket} \land \text{gc\_watermark}[i] = b - 1`$), all local bucket-$b$ shards are in `settled_msgs[i]` with no active execution/handoff, and all unfenced peers have acknowledged `SETTLE`/`TOMB`, node $i$ atomically advances `gc_watermark[i] <- b` and physically removes bucket $b$'s `durable_chunks`, `tombstones`, and `settled_msgs`. Outside observer mode, inbound `HANDOFF`/`TOMB`/`SETTLE` from a fenced sender triggers `REJOIN_SYNC` without local mutation; from an unfenced sender with `MsgBucket(m) <= gc_watermark[dst]`, `HANDOFF`/`TOMB` ACK without mutating removed buckets, and `SETTLE` clears matching `pending_handoff`, merges `known_seq` via $\max$, and ACKs without rewriting removed buckets. Bucket reclamation state is $O(1)$ per node (`gc_watermark`), while active-entity cursors remain $O(|E_{\text{active}}|)$.
4. **Cold-start observer recovery (`ColdStartObserver`, `ObserverWriteGuardInv`, `ReplicaGCInv`)**: A cold-starting node enters `ColdStartObserver` (requiring drained RPCs, no pending handoff/transfer, and no valid local permit) and is blocked by `EnableObserverGuard` from execution, cancellation, suppression, handoff, permit transfer, fencing, and GC (`ObserverWriteGuardInv` verifies zero active requests, local permits, inflight counts, and pending transfers). It recovers via peer-to-peer `RECOVERY_SYNC_REQ` / `RECOVERY_SYNC_SNAP` without requiring a prior timeout fence: each peer returns its generation, watermark, settlement vector, and shared chunks/tombstones above its watermark; `ApplyRecoverySync` filters by both floors, aligns with sink generation/settled prefix, and exits observation only after all assigned steps are restored or settled; `SinkHeal` rebuilds sync obligations before writes. A non-replica watermark cannot certify settlement; `ReplicaGCInv` detects any pending replica falling below a GC floor even when another copy survives. (See §4 for prototype transport details.)

---

## 3. Protocol-Level TLA+ Formal Verification Matrix

### 1. Formal Modeling Principles

- **Zero-Oracle & single-epoch candidate bound**: Node actions inspect only local state, received packets, and `Sink` fence returns (never `alive[j]` or global fault counters). The v0.1 single-epoch model ($\text{sink\_gen} \in \{0,1\}$) enforces `ASSUME Cardinality(CrashableNodes) <= 1`; continuous faults across multiple candidate nodes require a multi-epoch ($\text{gen} \in \mathbb{N}$) extension.
- **Zero external `CONSTRAINT` pruning & pure weak fairness**: Resource/fault budgets (`MaxInFlight`, `MaxDrops`, `MaxDups`, `MaxCrashes`, `MaxReboots`, `MaxPermitSeq`) live inside `Next` guards; none of the 22 `.cfg` files uses `CONSTRAINT`, `ACTION_CONSTRAINT`, or `SF_vars`. `FairSpec` uses weak fairness (`WF_vars`) for protocol progress (including per-peer cold-recovery requests/delivery); faults, restarts, and client cancellations are unfair.
- **Invariants & liveness properties (with conditional gating)**: All 22 `.cfg` files attach against the same unmodified [formal/CausalQueueField.tla](formal/CausalQueueField.tla) **12 shared safety invariants** (`TypeOK`, `UnsettledReplicaDurabilityInv`, `StrictExactlyOnceNoFault`, `StrictOwnershipConservationInv`, `CausalOrderInv`, `DownstreamBoundInv`, `StrictPermitConservationInv`, `PermitTurnDedupInv`, `ZeroFaultCancelSuppressionInv`, `SinkActivePendingInv`, `MonotoneSinkLatticeInv`, `NoZombieResurrectionInv`) and **3 temporal liveness properties** (`EventualSettlement` / `AllTasksEventuallySettled` [same formula], `EventualBucketGC`, `EventualQuiescence`). Conditional gating: `StrictExactlyOnceNoFault` is gated by `~EnableFaults`; `StrictOwnershipConservationInv` by `EnableSafeGC`; `StrictPermitConservationInv`, `PermitTurnDedupInv`, and `ActiveGenPermitSum <= CMax` in `DownstreamBoundInv` by `EnablePermitConservation` (`Cardinality(sink_active) <= CMax` and `SinkActivePendingInv` are unconditional); `ZeroFaultCancelSuppressionInv` is conditioned on `cancelled_pre_mature[m]`. Slices 9–10 and negative controls 8–9 additionally check `ObserverWriteGuardInv` and `ReplicaGCInv`, and slice 9 / negative control 8 additionally check `PermitPingPongInv`.

### 2. Official SANY2 / TLC2 Verification Matrix

Complete raw outputs and `tla2tools.jar` SHA-256 are recorded in [results/tlc_verification.txt](results/tlc_verification.txt). Across all **10 positive exhaustive slices**, `TLC2` checked **`10,338,184` generated / `2,255,376` distinct states** (`exit=0`); across all **3 bounded-depth simulations**, `TLC2` checked **`10,779,795` states across `75,000` traces** (`depth <= 100`, `exit=0`).

BFS format: `generated / distinct / depth` (negative controls stop at counterexample). Sampling format: `checked states / traces / depth limit` (no distinct-state count or liveness proof).

| No. | Configuration file | Verification mode and coverage focus | Key parameters | Verification statistics and exit code |
|---|---|---|---|---|
| 1 | [CausalQueueField.tla](formal/CausalQueueField.tla) | `SANY2` | Syntax, semantics, and lint | `exit=0` |
| 2 | [CausalQueueField_Healthy.cfg](formal/CausalQueueField_Healthy.cfg) | Positive exhaustive slice 1: zero-fault core fields, same-bucket causal chain `1 -> 2`, `+2` hysteresis handoff `1 -> 3`, `CMax=1` permit transfer, whole-bucket GC | `Msgs={1,2,3}`, `CMax=1`, `MaxBucket=0`, `EnableFaults=FALSE` | `exit=0` · 409,476 / 129,164 / 55 |
| 3 | [CausalQueueField_CrossBucketCancel.cfg](formal/CausalQueueField_CrossBucketCancel.cfg) | Positive exhaustive slice 2: cross-bucket causal chain (`Msg 1 @ b=0 -> Msg 2 @ b=1`), cancellable successor, `CMax=2` permit conservation, cross-bucket GC cursor retention | `Msgs={1,2}`, `CancellableMsgs={2}`, `CMax=2`, `MaxBucket=1`, `EnableFaults=FALSE` | `exit=0` · 181,520 / 43,870 / 33 |
| 4 | [CausalQueueField_DelayCancelGC.cfg](formal/CausalQueueField_DelayCancelGC.cfg) | Positive exhaustive slice 3: delay bucket maturation, due execution vs. cancel race, `CMax=2` permit conservation, drops/dups, late-duplicate filtering after GC | `Msgs={4}`, `CancellableMsgs={4}`, `CMax=2`, `MaxBucket=1`, `MaxDrops=1`, `MaxDups=1` | `exit=0` · 173,065 / 34,974 / 21 |
| 5 | [CausalQueueField_FaultTakeover.cfg](formal/CausalQueueField_FaultTakeover.cfg) | Positive exhaustive slice 4 (`-lncheck final`): cross-bucket causal chain under halt/false-positive timeout fencing of owner+permit holder, `FENCE`/`REJOIN_SYNC` `known_seq` sync, replica-scoped catch-up | `Msgs={1,2}`, `CrashableNodes={1}`, `CMax=1`, `MaxBucket=1`, `MaxCrashes=1` | `exit=0` · 2,584,073 / 585,327 / 44 |
| 6 | [CausalQueueField_DelayFaultTakeover.cfg](formal/CausalQueueField_DelayFaultTakeover.cfg) | Positive exhaustive slice 5 (`-lncheck final`): halt/false-positive fencing of cancellable delay owner+permit holder, pre-/post-maturity cancel vs. takeover race, `Sink` fencing, permit re-minting | `Msgs={4}`, `CancellableMsgs={4}`, `CrashableNodes={2}`, `CMax=1`, `MaxBucket=1`, `MaxCrashes=1` | `exit=0` · 3,728,808 / 750,200 / 29 |
| 7 | [CausalQueueField_CrashRebootFence.cfg](formal/CausalQueueField_CrashRebootFence.cfg) | Positive exhaustive slice 6 (`-lncheck final`): crash-restart recovery (`CrashNode -> RebootNode -> AbortOrphanedExec -> SinkHeal`), full-path `Sink` fencing, restart catch-up | `Msgs={4}`, `CancellableMsgs={4}`, `CrashableNodes={2}`, `CMax=1`, `MaxBucket=0`, `MaxCrashes=1`, `MaxReboots=1` | `exit=0` · 1,664,639 / 355,005 / 28 |
| 8 | [CausalQueueField_PermitTurnDedup.cfg](formal/CausalQueueField_PermitTurnDedup.cfg) | Positive exhaustive slice 7 (`-lncheck final`): single-message (`Msgs={4}`) `rx_permit_turn` dedup under `CMax=2` (duplicate `NEED_PERMIT` / late `PROBE` neither re-arm `obs_ready` nor drain extra permits), false-positive fencing, GC | `Msgs={4}`, `CrashableNodes={1}`, `CMax=2`, `InitPermitNode=1`, `MaxBucket=1`, `MaxDups=1` | `exit=0` · 699,703 / 143,057 / 28 |
| 9 | [CausalQueueField_ProviderRebootDedup.cfg](formal/CausalQueueField_ProviderRebootDedup.cfg) | Positive exhaustive slice 8 (`-lncheck final`): single-message (`Msgs={4}`) same-generation provider crash-restart (`CrashNode -> RebootNode -> SinkHeal`) + duplicates (`MaxDups=1`), durable turn watermark retention | `Msgs={4}`, `CrashableNodes={1}`, `CMax=2`, `InitPermitNode=1`, `MaxBucket=0`, `MaxInFlight=3`, `MaxDups=1`, `MaxCrashes=1`, `MaxReboots=1` | `exit=0` · 555,662 / 131,178 / 26 |
| 10 | [CausalQueueField_PermitSurplusHysteresis.cfg](formal/CausalQueueField_PermitSurplusHysteresis.cfg) | Positive exhaustive slice 9 (`-lncheck final`): two competing owners, permit surplus/quantum yield hysteresis (`PermitYieldQuantum=1`) preventing pre-dispatch ping-pong (`PermitPingPongInv`) | `Msgs={1,4}`, `CMax=2`, `InitPermitNode=3`, `PermitYieldQuantum=1`, `EnableFaults=FALSE` | `exit=0` · 73,183 / 21,552 / 38 |
| 11 | [CausalQueueField_ObserverRecoverySync.cfg](formal/CausalQueueField_ObserverRecoverySync.cfg) | Positive exhaustive slice 10 (`-lncheck final`): cold-start replica observer recovery via peer-to-peer `RECOVERY_SYNC_REQ`/`SNAP` without prior timeout fence (`ObserverWriteGuardInv`, `ReplicaGCInv`) | `Msgs={1}`, `CrashableNodes={2}`, `ColdRestartNodes={2}`, `CMax=1`, `MaxCrashes=1`, `MaxReboots=1` | `exit=0` · 268,055 / 61,049 / 27 |
| 12 | [CausalQueueField_Neg_NoGCWatermark.cfg](formal/CausalQueueField_Neg_NoGCWatermark.cfg) | Single-switch negative control 1: based on slice 3, flips only `EnableSafeGC = FALSE` | Disables `gc_watermark` entry interception | `exit=12` · 25,180 / 7,729 / 10 · `NoZombieResurrectionInv` |
| 13 | [CausalQueueField_Neg_NoCausalBarrier.cfg](formal/CausalQueueField_Neg_NoCausalBarrier.cfg) | Single-switch negative control 2: based on slice 1, flips only `EnableCausalBarrier = FALSE` | Disables execution-path predecessor causal barrier | `exit=12` · 3 / 3 / 2 · `CausalOrderInv` |
| 14 | [CausalQueueField_Neg_NoCancelBarrier.cfg](formal/CausalQueueField_Neg_NoCancelBarrier.cfg) | Single-switch negative control 3: based on slice 2, flips only `EnableCancelBarrier = FALSE` | Disables cancellation-settlement predecessor causal barrier | `exit=12` · 18 / 15 / 3 · `CausalOrderInv` |
| 15 | [CausalQueueField_Neg_NoTakeover.cfg](formal/CausalQueueField_Neg_NoTakeover.cfg) | Single-switch negative control 4: based on slice 4, flips only `EnableTakeover = FALSE` | Disables timeout fencing takeover and permit re-minting | `exit=11` · 156 / 84 / 5 · `Deadlock` |
| 16 | [CausalQueueField_Neg_NoPermitConservation.cfg](formal/CausalQueueField_Neg_NoPermitConservation.cfg) | Single-switch negative control 5: based on slice 1, flips only `EnablePermitConservation = FALSE` | Disables downstream concurrency permit conservation | `exit=12` · 8 / 7 / 3 · `DownstreamBoundInv` |
| 17 | [CausalQueueField_Neg_NoPermitTurnDedup.cfg](formal/CausalQueueField_Neg_NoPermitTurnDedup.cfg) | Single-switch negative control 6: based on slice 7, flips only `EnablePermitTurnDedup = FALSE` | Disables receiver-side `rx_permit_turn` deduplication | `exit=12` · 404 / 206 / 6 · `PermitTurnDedupInv` |
| 18 | [CausalQueueField_Neg_NoStartExecGuard.cfg](formal/CausalQueueField_Neg_NoStartExecGuard.cfg) | Single-switch negative control 7: based on slice 3, flips only `EnableStartExecGuard = FALSE` | Disables `StartExec` pending-state & in-flight mutual-exclusion guard | `exit=12` · 103 / 64 / 4 · `SinkActivePendingInv` |
| 19 | [CausalQueueField_Neg_NoPermitHysteresis.cfg](formal/CausalQueueField_Neg_NoPermitHysteresis.cfg) | Single-switch negative control 8: based on slice 9, flips only `EnablePermitHysteresis = FALSE` | Disables permit surplus/quantum yield hysteresis | `exit=12` · 8,926 / 3,610 / 16 · `PermitPingPongInv` |
| 20 | [CausalQueueField_Neg_NoObserverGuard.cfg](formal/CausalQueueField_Neg_NoObserverGuard.cfg) | Single-switch negative control 9: based on slice 10, flips only `EnableObserverGuard = FALSE` | Disables cold-start observer write/GC guard | `exit=12` · 127 / 58 / 5 · `ReplicaGCInv` |
| 21 | [CausalQueueField_CombinedSim.cfg](formal/CausalQueueField_CombinedSim.cfg) | Bounded-depth multi-fault random trace sampling A: fault target node 1 (`-workers 5 -depth 100 -simulate num=5000`) | `Msgs={1,2,3,4}`, `CancellableMsgs={2,4}`, `CrashableNodes={1}`, `CMax=2`, `MaxBucket=1`, `MaxDrops=2`, `MaxDups=2`, `MaxCrashes=1`, `MaxReboots=1` | `exit=0` · 3,545,214 / 25,000 / ≤100 · mean 77 |
| 22 | [CausalQueueField_CombinedSim_Node2.cfg](formal/CausalQueueField_CombinedSim_Node2.cfg) | Bounded-depth multi-fault random trace sampling B: fault target node 2 (`-workers 5 -depth 100 -simulate num=5000`) | `Msgs={1,2,3,4}`, `CancellableMsgs={2,4}`, `CrashableNodes={2}`, `CMax=2`, `MaxBucket=1`, `MaxDrops=2`, `MaxDups=2`, `MaxCrashes=1`, `MaxReboots=1` | `exit=0` · 3,787,442 / 25,000 / ≤100 · mean 75 |
| 23 | [CausalQueueField_PermitTurnDedup_Sim.cfg](formal/CausalQueueField_PermitTurnDedup_Sim.cfg) | Bounded-depth cross-phase two-bucket permit turn dedup sampling C: 3-message `NEED_PERMIT` relay & later-bucket requests (`-workers 5 -depth 100 -simulate num=5000`) | `Msgs={1,2,3}`, `CrashableNodes={2}`, `CMax=2`, `InitPermitNode=3`, `MaxBucket=1`, `MaxInFlight=5`, `MaxDups=1` | `exit=0` · 3,447,139 / 25,000 / ≤100 · mean 75 |

**Honest disclosure on `Neg_NoPermitHysteresis` and `Neg_NoObserverGuard`**:
- `Neg_NoPermitHysteresis` catches a two-owner pre-dispatch permit round trip (`exit=12`, `PermitPingPongInv`), **not an infinite livelock**, because every directed link has a finite `MaxPermitSeq`. In supplementary sensitivity runs (omitting `PermitPingPongInv`, `EventualBucketGC`, `EventualQuiescence`), exhausting the finite transfer budget triggers `exit=11` (`Deadlock`) for both `CMax=2` (`2,519,968 / 778,619 / depth 50`) and `CMax=1` (`70,230 / 24,596 / depth 38`), while re-running the `CMax=1` control with `-deadlock` isolates temporal `Stuttering` violating `AllTasksEventuallySettled` (`exit=13`, `76,805 / 26,415 / depth 46`), distinct from safety `exit=12`; corresponding positive baselines pass (`exit=0`).
- `Neg_NoObserverGuard` catches premature GC of a still-pending replica (`ReplicaGCInv`), not loss of both copies.

### 3. Key Defects Caught and Closed by Formal Verification

1. **Cancellation bypassing predecessor barrier (`EnableCancelBarrier`)**: Decoupled non-blocking queue `tombstones` from predecessor-gated sink `Cancelled` settlement; locked by [CausalQueueField_Neg_NoCancelBarrier.cfg](formal/CausalQueueField_Neg_NoCancelBarrier.cfg).
2. **Cross-bucket cursor loss under GC + takeover**: Added component-wise $\max$ `kseq` propagation to `FENCE`, `FENCE_ACK`, and `REJOIN_SYNC` so bucket-1 successors do not deadlock after bucket-0 GC and node-1 fencing (slices 2 & 4).
3. **Non-replica `REJOIN_SYNC` watermark deleting unsettled shards ($k < N$)**: Restricted watermark settlement acceptance to `src \in MsgReplicas(m)` and added `UnsettledReplicaDurabilityInv`.
4. **Sink `StartExec` admission race (`EnableStartExecGuard`, `SinkActivePendingInv`)**: Required `sink_state[m] = "Pending"`, no same-message `sink_active` entry, and valid generation fence across `StartExec`/`FinishExec`/`SuppressCancelled`/`IssueCancel`; locked by [CausalQueueField_Neg_NoStartExecGuard.cfg](formal/CausalQueueField_Neg_NoStartExecGuard.cfg).
5. **Reordered in-flight `PERMIT` clearing new-turn `obs_ready` livelock**: Closed by purely local monotonic `LocalPermitTurn(i)` and same-direction `pending_permit` serialization.
6. **`SETTLE` overtaking `HANDOFF_ACK` causing phantom ownership reclaim**: Caught by [CausalQueueField_CombinedSim_Node2.cfg](formal/CausalQueueField_CombinedSim_Node2.cfg); closed by clearing `pending_handoff` on `SETTLE`, guarding all 5 reclamation/self-heal branches with `settled_msgs`/`gc_watermark`, and strengthening `StrictOwnershipConservationInv`.
7. **Duplicate `NEED_PERMIT`/late `PROBE`, same-generation provider restart, and `PERMIT_ACK(ready=FALSE)` starvation (`EnablePermitTurnDedup`, `PermitTurnDedupInv`)**: Closed by making `(obs_ready, rx_permit_turn, last_permit_turn)` generation-durable across same-generation restarts, applying the 3-branch `PERMIT_ACK` rule (clearing `obs_ready` without advancing `rx_permit_turn` on `ready=FALSE`), and locking with [CausalQueueField_Neg_NoPermitTurnDedup.cfg](formal/CausalQueueField_Neg_NoPermitTurnDedup.cfg), slices 7–8, and sampling C.

---

## 4. Preconditions, Applicability Boundaries, and Model–Prototype Consistency

The following boundaries govern this protocol and are the single authoritative record of differences between this v0.1 TLA+ specification and the companion C++20 prototype:

1. **No global strict total order or cross-entity atomic transactions**: Ordering holds only within each `entity_id`; global cross-entity total order or multi-entity atomic transactions require a central sequencer or synchronous consensus.
2. **Hard dependency on a linearizable downstream `Sink`**: Lock-free transfer and takeover require atomic generation-fence checks and `Pending -> Executed | Cancelled` CAS at the sink; bare external side-effect endpoints degrade to at-least-once at failover boundaries.
3. **Replica durability, pre-propagation boundary, and anti-degeneration limits**: Unsettled durability requires `simultaneous_crashes + permanent_false_fences < k` within each $R(m)$. `Init` starts **after** both replicas exist; local flush-before-send protects local recovery only, and **there is no storage-layer cross-replica write quorum** (a lone copy lost together with its node before peer propagation is an explicit physical boundary). Recovery remains leaderless and symmetric without election or coordinator patches.
4. **Time-bucket resolution and physical clock skew**: Conservation laws (ownership and permits) are clock-free, but delay bucket maturation ($b \ge 1$) depends on coarse-grained bucket width $\Delta t$ and requires cross-node clock skew smaller than the sealing safety margin (plus monotonic clock and rejection of writes to `b <= mature_bucket`).
5. **Space complexity, entity retirement, and per-entity serial throughput**: At the linearizable sink, the GC floor and each retained bucket fence cost $O(1)$ apiece (total proportional to retained buckets after `gc_watermark` pruning), with no unbounded terminal history needed for arbitration. Entity cursors cost $O(|E_{\text{active}}|)$ and have horizon $+\infty$ relative to bucket GC; the in-memory sink retains seen entity prefixes until explicitly retired (requiring explicit close, elapsed TTL, no unsettled work, and `settled_seq >= known_seq`; inactivity alone is insufficient). Per-entity throughput is capped serially at $1 / L_{\text{sink}}$; hotspots must split into sub-entity keys.
6. **Contiguous closed entry sequence numbers and single-hop handoff scope**: The spec assumes contiguous predecessor-closed `seq` starting from `0`; re-admitting archived entities requires durably aligning `base_seq[e]` at the sink and replicas first. Ownership handoff in v0.1 verifies only single-hop transfers (`handoff_ver \in {0,1}`) from static initial bucket-0 counts.
7. **Delivery boundary of this repository vs. companion C++20 prototype (`causal-fields/field-engine`)**:
   - **This repository (`causal-queue-field`)** delivers only the protocol-level TLA+ specification, 22 `.cfg` files, `SANY2`/`TLC2` verification records, and theory notes; it contains no production storage, transport, or local atomic Outbox code. Its bounded v0.1 model uses one global `sink_gen \in {0,1}`, `Cardinality(CrashableNodes) <= 1`, whole-sink drain `sink_active = {}` on takeover (fenced live nodes stay stepped down), local replica settlement + ACK GC, and per-node completion counting (`PermitYieldQuantum=1`).
   - **Companion prototype ([causal-fields/field-engine](https://github.com/causal-fields/field-engine))** is a separate C++20 runtime prototype providing Tier 4 evidence (unit tests, sanitizers, single-host multi-process POSIX UDP fault injection); Tier 3 in this repository denotes bounded `TLC2 -simulate` sampling only. **There is no machine-checked refinement proof** from this TLA+ model to `field-engine`. Key concrete differences:
     - *Leaderless epoch & per-slot fencing*: `field-engine` replaces the model's global `sink_gen \in {0,1}` and whole-sink drain with leaderless per-bucket `epoch_gen = (round << 16) | owner_node_id` competition and independent per-slot `slot_gen` claims where only the affected slot must drain.
     - *Permit hysteresis & turn replay*: `field-engine` compares confirmed idle slots to ready work, counts completions per slot (default quantum `2`) rather than per node, and replays persisted permit flux to restore served requester turns without reconstructing a global generation.
     - *GC frontier & routine transport*: `field-engine`'s contiguous GC frontier waits for the whole unfenced membership (a slow member can stall reclamation and grow retained storage without gating writes; timeout fencing removes that dependency while remaining members still close the prefix), uses compact frontier heartbeats and on-demand slab pulls for routine sync, implements segmented local WAL (flush-before-send) and POSIX UDP transport, and supports a `SupersededByCoalesce` witness (a higher committed same-key version on another sequence enabling pre-sealing settlement while still passing predecessor barrier and sink arbitration; not modeled in TLA+).
8. **Bounded slice-scope limits**: The cold-start slice (`ObserverRecoverySync`) has no drops, duplicates, or cancellable messages, and does not verify in-flight rights recovery, pre-propagation data loss, continuous faults, or hot-key coalescing. The permit hysteresis slice (`PermitSurplusHysteresis`) checks a two-owner pre-dispatch round trip, not a general starvation bound.
