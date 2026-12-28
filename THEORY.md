**English** | [简体中文](docs/zh-CN/THEORY.md)

# Causal Fields & Controlled Algebraic Reduction: Theory Notes

This document sets out the underlying algebraic structures, the four orthogonal causal layers, the model preconditions, and the non-applicable scenarios that support the "resource quota conservation field" and the "causal queue and delay scheduling field". All verified conclusions are strictly confined to the parameter bounds of the corresponding TLA+ formal specifications and prototype measurements; extension ideas for which no formal specification or code verification has been written are labeled separately.

---

## 0. Evidence Tiers and Verification Scope Matrix

Per the repository guidelines in [AGENTS.md](AGENTS.md), the mechanisms covered in this document are strictly classified into four categories by their actual evidence tier:

| Mechanism scope | Evidence tier | Artifacts and boundary |
|---|---|---|
| Leaderless $k=2$ replica immutable persistence ($N=3, f=1$), per-entity $`(\text{entity\_id}, \text{seq})`$ dual-path (execution and cancellation) causal barrier, single-hop `+2` hysteresis transfer of unit-mass shard ownership, zero-oracle generation-fenced takeover + mutually exclusive in-flight admission and conditional atomic terminal-state arbitration at a linearizable downstream sink (`Sink`) (`SinkActivePendingInv`, `MonotoneSinkLatticeInv`), exact per-generation downstream $C_{\max}$ concurrency permit conservation with generation-durable receiver-side turn deduplication (`rx_permit_turn`, `PermitTurnDedupInv`), monotonic cancellation tombstones with replica-scoped safe whole-bucket reclamation | **Bounded exhaustive formal verification** (official Java `SANY2` + `TLC2`, 8 positive exhaustive slices + 7 single-boolean-switch-flip negative controls, restricted to $N=3, k=2, f=1$, single epoch $`\text{gen} \in \{0,1\}`$, and the single-candidate-node bound `ASSUME Cardinality(CrashableNodes) <= 1`; continuous fault tolerance across multiple candidate nodes requires extending to a multi-epoch model) | [AXIOMS.md](AXIOMS.md), [formal/CausalQueueField.tla](formal/CausalQueueField.tla), [results/tlc_verification.txt](results/tlc_verification.txt) |
| A combined model with all 4 messages, a cross-bucket causal chain, two cancellable tasks, two concurrency permits ($C_{\max}=2$), and packet loss/duplication/node crash-restart all enabled, plus a 3-message cross-phase `PERMIT_ACK(ready=TRUE)` two-bucket permit turn deduplication model | **Bounded-depth random trace sampling** (official `TLC2 -workers 5 -depth 100 -simulate num=5000`, three configurations totalling `75,000` bounded random traces with `depth <= 100`; no claim that every sampled trace reaches terminal quiescence; `10,734,052` states checked in total) | [formal/CausalQueueField_CombinedSim.cfg](formal/CausalQueueField_CombinedSim.cfg), [formal/CausalQueueField_CombinedSim_Node2.cfg](formal/CausalQueueField_CombinedSim_Node2.cfg), [formal/CausalQueueField_PermitTurnDedup_Sim.cfg](formal/CausalQueueField_PermitTurnDedup_Sim.cfg), [results/tlc_verification.txt](results/tlc_verification.txt) |
| Scalar and multi-dimensional vector resource quota conservation fields (monotonic directed-edge flux continuity equation, zero-global-clock echo damping, lock-free anti-starvation, and ring-deadlock convergence), a real-disk flushed local WAL and authenticated UDP transport prototype, two-phase bad-disk freeze-and-write-off | **Independent formal verification and prototype measurements in a companion repository** (it and this repository's queue protocol are two separate subsystems; cross-system integration requires a local atomic Outbox or a shared WAL) | Companion repository `causal-fields/conservation-field` |
| Seal-then-scalarize of a keyed consumed-request set (`Keyed ConsumedSet`), multi-level segmented statistical semiring reduction, causal-horizon pending-finality tie-breaking function | **Theoretical discussion and engineering design ideas** (no TLA+ specification or engineering code has been written; this document only states their algebraic necessary and sufficient conditions and degradation boundaries) | Basis 4 in Section 2 and Subsection 2 of Section 4 of this document |

---

## 1. Problem Background: Information Loss from Premature Scalarization

In asynchronous networks with packet-loss retransmission, timeout retries, and node failover, the conflict between "high-concurrency lock-free updates" and "precise state consistency" largely stems from **prematurely compressing discrete events into identity-free scalars (for example, directly performing an in-place overwrite `count <- count + 1`)** within the active concurrency window.

When two independent requests are directly accumulated and overwritten into a single scalar register `2`, the system irreversibly discards two kinds of information:

1. **Operand identity**: which two source-side request identifiers ($`\text{req\_id}_a, \text{req\_id}_b`$) produced these two state changes;
2. **Spatial, causal, and time-bucket coordinates (positional coordinates)**: on which node $i$ each change occurred, which causal sequence number $s$ of which entity identifier $e$ it belongs to, and which discrete due-time bucket $b$ it falls in.

Once these identities and coordinates are erased early, within a window where retries have not yet converged, any node that receives a timed-out retransmitted request cannot distinguish, from the scalar `2` alone, between "a historical replay already counted in `2`" and "a brand-new, valid third request". To compensate for the ambiguity introduced by premature scalarization, systems often have to introduce a single-leader serial log or cross-node mutual-exclusion locks on the write hot path.

The protocol design discussed in this document follows a two-phase principle:

```math
\text{retain identities and coordinates in the active window (lock-free monotonic propagation and conserved transfer)} \;\xrightarrow{\;\text{local causal-cut sealing and closure}\;}\; \text{reduce and reclaim historical detail per algebraic preconditions}
```

- **Retain operation coordinates before sealing**: during the active window, while network retransmissions, concurrent transfers, and delay waits are still outstanding, retain request identity, per-entity causal sequence numbers, cumulative directed-edge flux, and bucket numbers, so that hot-path state propagation is freed from cross-entity global locks;
- **Controlled reduction by boundary after sealing**: once a local barrier proves that a discrete time bucket "has closed its write entry, all local replica shards have reached terminal settlement, and all live unfenced peers have acknowledged propagation", the bucket's shard payloads and tombstone sets are physically removed immediately. It must be stated honestly that whole-bucket reclamation compresses the **per-node bucket-history watermark** into a single $O(1)$ integer `gc_watermark[i]`, but in order to support cross-bucket causal ordering, **the latest settlement cursors of active entities, `known_seq[i][e]`, still occupy $O(|E_{\text{active}}|)$ space** (see Basis 4).

---

## 2. Four Algebraic and Protocol Construction Bases

### Basis 1: Strict Distinction Between Monotonic Join-Semilattices and Linearizable Mutually Exclusive Terminal-State Arbitration

In distributed protocol design, one must strictly distinguish **propagated state that genuinely satisfies the join-semilattice axioms** from **conditional atomic arbitration between mutually exclusive terminal states**; the two must not be conflated:

1. **Queue-layer monotonic join-semilattice $(S, \sqcup)$**:
   The following three kinds of local and cross-replica synchronized state form monotonic join-semilattices satisfying commutativity ($x \sqcup y = y \sqcup x$), associativity ($`(x \sqcup y) \sqcup z = x \sqcup (y \sqcup z)`$), and idempotence ($x \sqcup x = x$):
   - **Cancellation-intent tombstone set**: $`\text{tombstones}[i] \leftarrow \text{tombstones}[i] \cup \{m\}`$ (set union $\cup$ as the join operator; it records cancellation intent and is not directly equivalent to the final arbitration result);
   - **Local settled-message set**: $`\text{settled\_msgs}[i] \leftarrow \text{settled\_msgs}[i] \cup \{m\}`$;
   - **Per-entity known settlement cursor**: $`\text{known\_seq}[i][e] \leftarrow \max(\text{known\_seq}[i][e], s)`$ ($\max$ as the join operator).

   These states converge monotonically under reordering, retransmission, and multi-hop synchronization without any central lock.

2. **Mutually exclusive terminal-state arbitration at the downstream sink (not a join-semilattice; relies on linearizable conditional atomic transitions)**:
   The lifecycle state space of a single task at the downstream sink (`Sink`) is $`\{\text{Pending}, \text{Executed}, \text{Cancelled}\}`$, where $\text{Pending} \prec \text{Executed}$ and $\text{Pending} \prec \text{Cancelled}$, but **$`\text{Executed}`$ and $\text{Cancelled}$ are two mutually exclusive, incomparable absorbing terminal states, and no least upper bound $\text{Executed} \sqcup \text{Cancelled}$ exists**.
   Therefore, when "bucket-due execution (`StartExec`/`FinishExec`)" races with "concurrent cancellation after maturity (`SuppressCancelled`/`IssueCancel`)", or when an old generation re-dispatches after a node timeout takeover, **an uncoordinated join-semilattice alone cannot independently decide a unique terminal state on both sides of a partition**. The protocol architecturally and explicitly depends on a **shared linearizable downstream arbitration sink (Linearizable Downstream `Sink`)**, which checks the generation fence, in-flight mutual exclusion, and the conditional atomic state transition (Conditional Atomic Transition / CAS) separately for three classes of actions:
   - **Execution admission (`StartExec`)**: after checking the caller's generation fence ($`\text{node\_gen}[i] = \text{sink\_gen} \land i \neq \text{sink\_fenced}`$) and the predecessor causal barrier, the execution token is admitted into `sink_active` and the local in-flight permit `node_inflight` is occupied only if $`\text{sink\_state}[m] = \text{Pending}`$ and there is no in-flight execution of the same message ($`\neg\exists \text{req} \in \text{sink\_active} : \text{req.msg} = m`$); if $`\text{sink\_state}[m] \neq \text{Pending}`$ (already in an absorbing terminal state), the sink leaves `sink_active` and `node_inflight` unchanged and returns the settled cursor `sink_seq[e]` so the node can settle locally;
   - **Execution completion (`FinishExec`)**: requires holding a matching active execution token $`\text{req} \in \text{sink\_active}`$ with a valid token generation fence ($`\text{req.gen} = \text{sink\_gen} \land \text{req.node} \neq \text{sink\_fenced}`$); with $`\text{sink\_state}[m] = \text{Pending}`$, it atomically transitions to $\text{Executed}$ (producing $1$ downstream side effect and advancing `sink_seq[e]`) and removes the token from `sink_active`;
   - **Cancellation terminal settlement (`SuppressCancelled` / `IssueCancel`)**: atomically transitions to $\text{Cancelled}$ and advances `sink_seq[e]` only if the bucket has matured ($`\text{MsgBucket}(m) \le \text{mature\_bucket}`$), the generation fence is valid, $`\text{sink\_state}[m] = \text{Pending}`$, there is currently no in-flight execution ($`\neg\exists \text{req} \in \text{sink\_active} : \text{req.msg} = m`$), and the predecessor causal barrier has been cleared ($`\text{sink\_seq}[e] \ge \text{MsgSeq}(m) - 1`$);
   - **Absorbing fixed point**: once $\text{Executed}$ or $\text{Cancelled}$ is entered, that state becomes an absorbing fixed point; any subsequent late replay will neither re-enter `sink_active` nor produce an additional side effect (`sink_effect_count[m] <= 1`).

### Basis 2: Coordinate-Carrying Conservation Laws and the Boundary of Clock Assumptions

Resources constrained by a total cap are not represented as shared coordinate-free counters; instead, discrete conservation relations are maintained over explicit coordinates:

- **Spatial monotonic directed-edge flux conservation** (companion repository `conservation-field`): the local available quota of node $i$ is determined by its initial endowment $Q_i^0$, its locally committed deductions $c_i$, and the monotonically accumulated send/receive flux on directed edges:

  $`\displaystyle a_i = Q_i^0 - c_i + \sum_{k \neq i} \text{recv}_{i \leftarrow k} - \sum_{j \neq i} \text{sent}_{i \to j}, \quad 0 \le \text{recv}_{j \leftarrow i} \le \text{sent}_{i \to j}`$

  Packets in flight correspond to non-negative in-flight flux $`\text{sent}_{i \to j} - \text{recv}_{j \leftarrow i} \ge 0`$; packet loss only temporarily freezes the in-flight share and never inflates the total out of nothing.
- **Unit-mass shard ownership conservation** (Field A of this repository, `StrictOwnershipConservationInv`): over the set of unfenced active-epoch nodes $V_{\text{live}}$, for every unsettled message $m$, the sum of locally held mass and in-flight handoff mass not yet merged by the receiver always satisfies:

  $`\displaystyle \text{LiveOwnerMass}(m) + \text{LiveHandoffMass}(m) \le 1`$

  and when $m$ is in the $\text{Pending}$ state and all nodes in $V_{\text{live}}$ have converged to the current `sink_gen`, this mass sum equals exactly $1$. Nodes hand off a single shard only when the discrete backlog-difference threshold $`\text{ActiveOwnedCount}(i) \ge \text{obs\_owned}[i][j] + 2`$ is met, eliminating round-trip oscillation when the difference is $1$ (note: the v0.1 formal specification verifies single-hop handoff `handoff_ver` $`\in \{0, 1\}`$ based on the static initial bucket $0$ holding estimate `InitialOwnedCount`, and does not model multi-hop rebalancing under continuous dynamic load broadcasting).
- **Exact generation-scoped downstream concurrency permit conservation** (Field B of this repository, `StrictPermitConservationInv`): over the set of currently valid-generation nodes $`V_{\text{valid}} = \{i \in V : \text{node\_gen}[i] = \text{sink\_gen} \land \neg\text{fenced\_self}[i] \land i \neq \text{sink\_fenced}\}`$, the sum of local idle permits, in-flight unreceived permits, and the number of active requests currently executing downstream is strictly conserved:

  $`\displaystyle \text{IdleGenPermitSum} + \text{InFlightGenPermitSum} + |\text{sink\_active}| = C_{\max}`$

  thereby strictly guaranteeing $`|\text{sink\_active}| \le C_{\max}`$ under arbitrary packet loss, retransmission, node crashes, and concentrated due-time bursts.
- **Honest distinction of clock dependence**: the three conservation laws above (directed-edge quota conservation, shard ownership transfer, and $C_{\max}$ concurrency permit conservation) are **entirely independent of physical wall-clock synchronization**; however, **the maturation of delay time buckets ($b \ge 1$) in Axiom 4 of this repository depends on a coarse-grained physical clock in implementation**, requiring cross-node clock skew strictly smaller than the bucket-sealing safety margin ($|\Delta t_{\text{skew}}| < \Delta_{\text{seal}}$). "Zero global clock at the quota layer" must not be extrapolated to "no clock constraint at the delay scheduling layer".

### Basis 3: Locally Verifiable Replica-Scoped Causal-Cut Closure

To physically reclaim completed history without compromising monotonic safety, the timeline is divided into discrete time buckets $`\{0, 1, \dots, B_{\max}\}`$, and node $i$ advances its bucket GC watermark `gc_watermark[i]` from $b - 1$ to $b$ only when it locally verifies that all three of the following conditions are closed:

1. **Bucket write sealing**: $`b \le \text{mature\_bucket}`$ and $`\text{gc\_watermark}[i] = b - 1`$; bucket $b$ no longer accepts new shard writes;
2. **All local replica shards terminally settled**: node $i$ has no in-flight handoff or active execution for bucket $b$, and every local replica shard in `durable_chunks[i]` belonging to bucket $b$ has entered `settled_msgs[i]` and released `owns[i][m]`;
3. **Live-peer propagation barrier closed**: all `SETTLE` and `TOMB` synchronizations for bucket $b$ initiated by node $i$ have been acknowledged by their unfenced target peers (or node $i$ itself has been fenced and has no active execution, in which case it silently cleans up settled buckets locally after collecting all replica settlement acknowledgements).

**Replica-scoped watermark safety constraint (`UnsettledReplicaDurabilityInv`)**: in a $k < N$ replica topology (such as $N = 3, k = 2$), a local `gc_watermark[src] >= b` at node $\text{src}$ **proves only that the bucket $b$ replicas held by $\text{src}$ itself have been settled; it does not imply that other shards $m' \notin R^{-1}(\text{src})$ never held by $\text{src}$ have been settled**. Therefore, a fenced or restarting catch-up node $\text{dst}$ processing `REJOIN_SYNC` must never delete local unsettled `durable_chunks[dst]` based solely on a non-replica node's `gc_watermark`; it may mark $m$ as settled only if $m \in \text{pkt.settled}$ or $\text{src} \in R(m) \land \text{MsgBucket}(m) \le \text{pkt.wm}$, after which the local `WholeBucketGC` safely removes it once all shards in the bucket are settled.

### Basis 4: Controlled Reduction After Sealing and Its Necessary and Sufficient Preconditions

After the cut is closed, the reduction map $\pi$ from detailed sets to compact summaries depends on whether the target algebra is an **idempotent semilattice** or a **non-idempotent additive structure**:

1. **The "bucket watermark + active-entity cursor" reduction of the causal queue field (formally verified in this repository)**:
   After bucket $b$ is closed, its shard payloads, cancellation tombstones, and per-message synchronization slots are all physically removed:
   - **Bucket-history dimension**: compressed into a single per-node $O(1)$ monotonic integer `gc_watermark[i] = b`. For inbound incremental data packets (`HANDOFF`, `TOMB`, `SETTLE`), if the sender has been marked as fenced by the receiver (`peer_fenced[dst][src] = TRUE`), the receiver takes the fence branch directly and returns `REJOIN_SYNC`; for late duplicate packets from an unfenced sender (`~peer_fenced[dst][src]`) satisfying $`\text{MsgBucket}(m) \le \text{gc\_watermark}[\text{dst}]`$, `HANDOFF` and `TOMB` leave the in-bucket shard and tombstone sets unchanged at the entry point and reply directly with `HANDOFF_ACK` / `TOMB_ACK`; a late `SETTLE` likewise never rewrites `durable_chunks`, `tombstones`, or `settled_msgs` into a removed bucket, but still idempotently clears the matching `pending_handoff[dst]`, merges the causal cursor `known_seq[dst][e]` by component-wise $\max$, and replies `SETTLE_ACK`, strictly preventing zombie resurrection (`NoZombieResurrectionInv`);
   - **Cross-bucket entity causal dimension**: so that a same-entity successor message $(e, s + 1)$ in a later bucket $b' > b$ can still verify that its predecessor has been settled after bucket $b$ has been physically deleted, nodes must retain the entity-indexed causal cursor `known_seq[i][e]`, and carry and merge this cursor vector by component-wise $\max$ in the `FENCE`, `FENCE_ACK`, and `REJOIN_SYNC` fence control packets (preventing node $A$ from losing cross-bucket predecessor settlement evidence when it crashes or is taken over after reclaiming bucket $0$, which would permanently deadlock the bucket $1$ successor). The space complexity of this cursor is **$`O(|E_{\text{active}}|)`$** (proportional to the number of active entities, not unconditionally $O(1)$; when the entity set grows without bound, an implementation needs entity idle-lease expiry or epoch snapshot archiving to reclaim cursors of cold entities).

2. **Finite-measure zero-intersection / disjointness necessary and sufficient condition for additive-measure and semiring reductions (unverified extension discussion)**:
   For a general non-negative additive measure $\mu \ge 0$, under the **finite-measure precondition $\mu(X) < \infty, \mu(Y) < \infty$**, exact additivity $\mu(X \cup Y) = \mu(X) + \mu(Y)$ holds **if and only if the intersection has measure zero ($\mu(X \cap Y) = 0$)**; when every discrete element of a finite set carries a strictly positive finite weight (for example, when counting request cardinality $|X|$, each element has weight $1 > 0$), $\mu(X \cap Y) = 0$ degenerates to strict set disjointness ($X \cap Y = \emptyset$). Therefore, when the target summary contains a strictly positively weighted count or a non-idempotent arithmetic accumulation, the detailed sets being reduced must first be idempotently deduplicated within the active window and sealed along disjoint cuts:
   - **Two hard preconditions for scalarizing a keyed consumed-request set (`Keyed ConsumedSet`)** (no TLA+ verification written):
     (a) *Cross-node retry attribution and explicit release credentials*: if a client, facing an unknown outcome after a timeout, retries the same `req_id` against different nodes $A$ and $B$ in turn, both nodes may each have reserved $1$ unit of quota locally; a plain set union $S_A \cup S_B$ can only detect the duplicate `req_id` during later synchronization and **cannot automatically return the duplicated reservation**. Safely releasing the surplus reservation requires introducing a deterministic winner-node attribution rule (such as lowest `(timestamp, node_id)` wins) and issuing a one-time release record bound to a unique credential ID; blindly adding back a scalar without an idempotency key is strictly prohibited;
     (b) *All-node write-sealing precondition*: before compressing the request-ID set of window $w$ into an irreversible scalar consumption count $c_i$, it must be confirmed that **all $N$ quota-holding nodes in the cluster (or all live members after generation-fence closure) have sealed window $w$ and passed the client's maximum retry period**; if a single node discards its deduplication table early while other nodes still allow old-window retries to be routed in, late retries will be misjudged as new requests.

---

## 3. Four-Layer Orthogonal Decomposition of "Causality" and Cross-Boundary Counterexamples

To avoid excessive global serialization or overlooking real external dependencies, the protocol strictly decomposes "causality" into four layers with orthogonal responsibilities:

| Layer | State objects | Responsibility | Corresponding formal properties |
|---|---|---|---|
| **Layer 1: Per-entity causal partial order** | $`(\text{entity\_id}, \text{seq})`$, `known_seq`, `sink_seq` | Strict ordering of state evolution within the same entity; operations across different entities are fully concurrent and commutative | `CausalOrderInv`: until the predecessor $(e, s-1)$ reaches terminal settlement, the successor $(e, s)$ may neither start execution nor be prematurely settled into the cancelled terminal state |
| **Layer 2: Conserved-quantity transport causality** | `handoff_ver`, `permit_sent_seq`, `permit_recv_seq` | Mass conservation and deduplication when shard ownership and concurrent execution permits are transferred between nodes | `StrictOwnershipConservationInv`, `StrictPermitConservationInv`, `DownstreamBoundInv` |
| **Layer 3: Communication echo and barrier causality** | `*_sync = 2`, `probe_sent`, `LocalPermitTurn`, `rx_permit_turn`, `last_permit_turn` | Purely local round-trip acknowledgement, bounding of non-monotonic demand turns with generation-durable turn deduplication, and propagation closure as a precondition for whole-bucket reclamation | `PermitTurnDedupInv`, `NoZombieResurrectionInv`, `EventualSettlement`, `EventualBucketGC` |
| **Layer 4: Generation-fenced terminal-state arbitration** | `sink_gen`, `sink_fenced`, conditional atomic transition $`\text{Pending} \to \{\text{Executed}, \text{Cancelled}\}`$ | Unique terminal-state decision when due execution and cancellation collide, under in-flight admission mutual exclusion, and under re-dispatch after crash/timeout takeover | `SinkActivePendingInv`, `MonotoneSinkLatticeInv` (including `MonotoneSinkExactlyOnceInv`) |

### Key Detail: Causal Decoupling of Cancellation-Intent Recording from Cancellation Terminal Settlement

In a Layer 1 entity causal chain $(e, 1) \to (e, 2)$, if the successor task $(e, 2)$ receives a client cancellation request while its predecessor $(e, 1)$ is not yet settled:
- **Queue-layer tombstone writes are non-blocking**: the replica immediately records $`\text{tombstones}[r] \leftarrow \text{tombstones}[r] \cup \{m_2\}`$ and synchronizes `TOMB` asynchronously, ensuring the cancellation intent is not lost;
- **Sink-layer terminal settlement is constrained by the predecessor barrier (`EnableCancelBarrier`)**: whether the active owner performs `SuppressCancelled` or a replica advances the `Sink` state after the bucket matures, both must wait for the predecessor $(e, 1)$ to reach terminal settlement first ($`\text{known\_seq}[i][e] \ge s - 1 \land \text{sink\_seq}[e] \ge s - 1`$); otherwise a causal inversion arises in which "the successor $(e, 2)$ settles its terminal state downstream first and advances `sink_seq = 2` while the predecessor $(e, 1)$ is still in flight and unsettled" (directly reproduced by the negative control [CausalQueueField_Neg_NoCancelBarrier.cfg](formal/CausalQueueField_Neg_NoCancelBarrier.cfg)).

### Cross-Layer Misuse Counterexample: Out-of-Band Channel Counterexample

**The "Layer 3 inter-node internal synchronization order" must not be relied upon as the "Layer 1 cross-request causal order".**

- **Counterexample construction**:
  Suppose a client submits change $m_1$ to node $A$ and, upon receiving a success response, immediately submits a successor change $m_2$ that depends on the result of $m_1$ to node $B$, via client-local logic or an external service RPC. The real causal chain $m_1 \to m_2$ is then carried through a **channel external to the system**, while the internal synchronization packets from node $A \to B$ may not yet have reached node $B$ due to network jitter. If the integrator mistakenly assigns $m_1$ and $m_2$ to two independent entity identifiers $e_1 \neq e_2$, node $B$ will execute $m_2$ directly without knowing that $m_1$ has not yet been settled.
- **Engineering correction rule**:
  Any ordering dependency chained across the system boundary (via a client, an external gateway, or a cross-service call) must be explicitly placed under the same `entity_id` at Layer 1 with an increasing `seq` (or explicitly carry a predecessor settlement credential), so that `CausalReadyLocal` and the downstream `sink_seq` barrier deterministically intercept and wait.

---

## 4. A Unified View of State Evolution and Unverified Extension Ideas

### 1. Algebraic Isomorphism Between Incremental Propagation and Catch-Up Synchronization, and Its Boundary

In the verified sublayers of queue tombstones, settlement sets, and causal cursors, node state consists of "sealed bucket watermark `gc_watermark` + entity settlement cursor vector `known_seq` + monotonic sets of active buckets", so that ordinary incremental packets (`TOMB`, `SETTLE`) and reconnection catch-up packets (`REJOIN_SYNC`) share the same set of idempotent merge rules.

Its boundary must also be stated honestly: **active shard ownership (`owns`) and per-generation concurrency permits (`local_permit`) are not uncoordinated join-semilattices during failover takeover**. Instead, they rely on `TimeoutFencePeer` advancing `sink_gen` at the linearizable `Sink` to revoke the fenced node's old-generation execution rights; afterwards, the fenced node converges to `fenced_self = TRUE` through the `Sink` fence rejection response or a replica peer's `REJOIN_SYNC`, and zeroes out its old-generation ownership and permits.

### 2. Unverified Theoretical Extension Discussion (Unverified Explorations)

> **Boundary statement**: the following two derivations are algebraic-structure discussions aimed at other state forms. **No corresponding TLA+ specification or engineering implementation has been written in this repository**, and they are not claimed as verified capabilities.

1. **Associative statistical semiring reduction over sealed disjoint intervals**:
   For a finite numeric sample stream carrying sample timestamp $t$, $`(\text{source\_id}, \text{bucket\_id}, \text{seq}, t, x)`$, suppose that within the active bucket `L0` the samples are first idempotently deduplicated as a set by the unique idempotency key $`(\text{source\_id}, \text{seq})`$ and the sealing watermark is closed, so that the finite sample sets of the sealed time buckets are pairwise disjoint ($A \cap B = \emptyset$), and that both direct in-bucket reduction and the summary merge operator $\oplus$ uniformly use the deterministic lexicographic total-order key $`k = (t, \text{source\_id}, \text{seq})`$ to break ties for the first and last samples (eliminating tie ambiguity when timestamps $t$ are equal, so that first/last selection satisfies strict associativity). Then the in-bucket detail can be mapped along the associative semiring into a fixed-length statistics tuple $\Sigma = (n, \sum x, \sum x^2, \min x, \max x, k_{\text{first}}, x_{\text{first}}, k_{\text{last}}, x_{\text{last}})$ (where $`k_{\text{first}} = (t_{\text{first}}, \text{source\_id}_{\text{first}}, \text{seq}_{\text{first}})`$, and likewise for $k_{\text{last}}$), plus an optional list of above-threshold outlier samples. Because the finite-set tuple includes the strictly positively weighted sample-count component $n = |A| < \infty$ (each sample has weight $1 > 0$; for a standalone finite non-negative additive measure $0 \le \mu(A), \mu(B) < \infty$, the necessary and sufficient condition for exact additivity is $\mu(A \cap B) = 0$), $\Sigma(A \cup B) = \Sigma(A) \oplus \Sigma(B)$ holds exactly component-wise if and only if $A \cap B = \emptyset$, which can be used for multi-level time-window pre-aggregation; conversely, before deduplication and sealing are complete ($A \cap B \neq \emptyset$), the count component $n$ (and $\sum x, \sum x^2$ when $x \neq 0$) is not idempotent and must not be merged early.
2. **Window-based deterministic tie-breaking that explicitly exposes a pending state**:
   For competitive state machines that may return "intent accepted, awaiting adjudication at window close (Pending Finality)" to the caller during the window, a pure-function deterministic ordering rule can be applied to the same sealed intent set, after the window is sealed by a live quorum, to select a unique winner. This pattern respects CAP / FLP constraints: by explicitly giving up the ability to "immediately commit irrevocable finality to both sides during a network partition", it gains local lock-free writes during the acceptance phase.

---

## 5. Non-Applicable Boundaries (Hard Counterexamples) and Domain-Agnostic Integration Contract

### 1. Five Categories of Hard Non-Applicable Scenarios

1. **Instantaneous, irrevocable external physical side effects during a partition, or a global strict total order across unrelated entities**:
   If an external side effect cannot be rolled back once triggered and must be released with zero waiting on a network island, or if the system requires a microsecond-level global strict total order between any two unrelated entity events, this violates Axiom 2's cross-entity commutativity premise and the partition conservation constraint; a single-leader sequencer or a synchronous consensus log must be used.
2. **Trade-off constraint of long-tail slow nodes blocking the whole-bucket sealing watermark**:
   If `gc_watermark` were advanced only after unconditional acknowledgements from all initial replicas, a single unreachable node could hold the active window open and cause storage to keep growing. Therefore, the protocol must bind timeout fencing eviction (`TimeoutFencePeer`) and reconnect self-fencing catch-up (`REJOIN_SYNC`), and strictly observe both the "replica-scoped settlement acknowledgement" of Basis 3 and the "fence packets carry the `known_seq` cursor" rule of Basis 4; neither may be omitted.
3. **Cardinality statistics and arbitrary multi-relation joins for which no fixed-length exact mergeable summary exists information-theoretically**:
   Exact distinct cardinality (such as `COUNT(DISTINCT elem_id)`) or arbitrary exact quantiles have no sublinear fixed-length exact mergeable summary in the information-theoretic sense (unless degraded to a bounded-error approximate sketch or the full detail is retained); ad hoc multi-table join queries not aligned by `entity_id` are likewise outside the scope of this model.
4. **High-frequency, non-monotonic, multi-field in-place random overwrites**:
   For conventional record-maintenance scenarios that perform high-frequency random overwrites of many non-monotonic attributes of the same record, forcibly decomposing them into semilattices or event streams introduces clock-skew conflicts and metadata bloat; using a mature relational transactional store directly is simpler and more reliable.
5. **Serial causal throughput ceiling of a single hot `entity_id`**:
   Within the same `entity_id`, `seq` is released only after `seq - 1` has reached terminal settlement. If a single downstream `Sink` execution has latency $L_{\text{sink}}$, the theoretical throughput ceiling of a single `entity_id` is strictly limited to $1 / L_{\text{sink}}$ (for example, with $L_{\text{sink}} = 5\text{ ms}$, the per-entity ceiling is $200\text{ ops/s}$). High-throughput aggregation hotspots must be split at the modeling layer into $K$ independent sub-entity keys (Sub-Entity Sharding).

### 2. Domain-Agnostic Integration Contract and Abstract State-Flow Illustration

When an upper-layer state machine integrates with this protocol, it needs to declare only three domain-agnostic contracts:

1. **A minimal causal-closure key `entity_id` and a predecessor-closed, contiguous, monotonic sequence number `seq`**: two operations share the same `entity_id` only when there is a strict ordering dependency between them; it is strictly prohibited to put all tasks globally under one constant key, and equally prohibited to split operations that have an out-of-band ordering dependency into different `entity_id`s. Sequence numbers of the same `entity_id` must be predecessor-closed (the formal specification explicitly constrains via `ASSUME` that they increase contiguously as `1, 2, ...` from the initial cursor `0` with no gaps, i.e., `seq > 1` implies the same-entity predecessor `seq - 1` exists; if snapshot truncation occurs in practice, a baseline cursor `base_seq[e]` must first be durably initialized at the downstream `Sink` and at every replica before `base_seq[e] + 1` is admitted).
2. **An operation identifier `msg_id / req_id` generated at the source and unchanged across retries**: the idempotency key must be generated at the request source and remain constant across all end-to-end timeout retransmissions.
3. **A generation fence and a conditional atomic terminal-state table at the linearizable downstream sink (`Sink`)**: the downstream executor must check the takeover generation fence and maintain each task's mutually exclusive absorbing terminal state with conditional atomic updates (CAS).

#### Abstract State-Flow Illustration: Bounded Permit Reservation + Coordination Between a Main Causal Chain and an Independent Cancellable Delay Task

Suppose a distributed resource-control system must simultaneously satisfy "the total allowance is never over-issued", "the main state chain advances with low latency", "a reclamation task is triggered automatically if work is not completed before a timeout", and "concentrated top-of-the-hour due times do not breach the downstream concurrency cap $C_{\max}$":

1. **Local permit reservation (quota conservation field)**: the caller, carrying a source-side `req_id`, atomically reserves $1$ unit of local available allowance at the nearest node; if this must later be coupled with a queue write, the entry node uses a local atomic Outbox (or a shared WAL) to guarantee that the quota reservation and the queue publication succeed or fail together.
2. **Decoupled publication of the main causal chain and the delay-timer sub-key (leaderless $k=2$ replicas)**:
   - The main state chain uses `entity_id = e` and writes the initialization task `(e, seq = 1, b = 0)` into the immediate bucket;
   - The delayed timeout check uses an independent timer sub-key `entity_id = e#timer` and writes a cancellable delay task `(e#timer, seq = 1, b = b_due)` into the target due bucket.
   - *Reason for decoupling*: if the delay task were mistakenly encoded on the main chain as `(e, seq = 2, b = b_due)`, then, constrained by the bucket-maturity condition $`b_{\text{due}} \le \text{mature\_bucket}`$, even if that delay task had a cancellation tombstone written early, the main chain's subsequent immediate task `(e, seq = 3, b = 0)` would be forced to block until $b_{\text{due}}$ matures before it could be settled. Splitting into `e` and `e#timer` and performing an atomic conditional transition on entity $e$'s terminal-state record at the downstream sink eliminates this blocking.
3. **Normal completion before maturity (silent tombstone suppression)**: if entity $e$ has already advanced on the main chain via `(e, seq = 2, b = 0)` into the completed state `Completed` before $b_{\text{due}}$ matures, it simultaneously writes the cancellation tombstone `TOMB` to the $k$ replicas of `e#timer`. When bucket $b_{\text{due}}$ matures, the active owner of `e#timer` settles the timer task locally via `SuppressCancelled`, consuming no $C_{\max}$ concurrency permit and triggering no downstream side-effect execution; once all tasks in the bucket are settled, the whole bucket is physically removed and `gc_watermark` advances.
4. **Concurrent race at the maturity boundary (linearizable sink atomically picks one)**: if the main chain's advance and the `e#timer` due execution reach the downstream sink concurrently at the moment $b_{\text{due}}$ matures, the sink performs a generation-fenced conditional atomic transition `Pending -> Completed` or `Pending -> Expired` on the entity state record:
   - If `Completed` transitions first: the due execution of `e#timer` hits an absorbing terminal state and returns idempotently as a no-op;
   - If `Expired` transitions first: the late main-chain completion request is explicitly rejected, and, as needed, a one-time allowance release instruction carrying a unique credential is issued to return the reserved quota.
5. **Smoothing of concentrated due-time traffic ($C_{\max}$ concurrency permit conservation field)**: even if a large number of uncancelled delay tasks in the same time bucket $b_{\text{due}}$ mature simultaneously, the total number of requests in active execution at the downstream sink across the whole cluster at any instant remains hard-bounded by the conserved permits ($`|\text{sink\_active}| \le C_{\max}`$), and the backlog drains smoothly at the permit turnover rate.
