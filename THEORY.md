**English** | [简体中文](docs/zh-CN/THEORY.md)

# Causal Fields & Controlled Algebraic Reduction: Theory Notes

Algebraic structures, four orthogonal causal layers, model preconditions, and non-applicable boundaries for the resource quota conservation field and the causal queue / delay scheduling field. Verified claims remain strictly within each model's parameter bounds; unverified extensions are explicitly labeled.

- **Tier 1 (Algebraic derivation)**: Fixed-horizon projection $\pi_W$ and algebraic reduction conditions in this document (not model-checked).
- **Tier 2 (Bounded exhaustive formal verification)**: Official `SANY2` + `TLC2` (`N=3, k=2, f=1`, $\text{gen} \in \{0,1\}$, `Cardinality(CrashableNodes) <= 1`, pure `WF_vars`, zero `CONSTRAINT`), 10 positive slices (`10,338,184` generated / `2,255,376` distinct) + 9 single-switch negative controls.
- **Tier 3 (Bounded-depth sampling)**: 3 `TLC2 -simulate` configs, `75,000` traces / `10,779,795` states checked (`depth <= 100`, zero violations; no terminal-quiescence claim per trace).
- **Tier 4 (Companion prototypes)**: [causal-fields/field-engine](https://github.com/causal-fields/field-engine) (C++20 runtime prototype; **no machine-checked refinement proof** from this TLA+ model) and [causal-fields/conservation-field](https://github.com/causal-fields/conservation-field) (separate quota-field subsystem; integration requires a local atomic Outbox or shared WAL).
- **Unverified extensions**: `Keyed ConsumedSet` scalarization, disjoint-interval statistical semiring reduction, and window-pending finality tie-breaking (§2 Basis 4, §4.2) have no TLA+ spec or code. For the complete 23-entry `TLC2` matrix and detailed model–prototype differences, see [AXIOMS.md](AXIOMS.md) §3.2 and §4.

---

## 1. Problem Background: Information Loss from Premature Scalarization

In asynchronous networks with retries and failover, conflict between lock-free concurrency and exact consistency largely stems from **prematurely collapsing discrete events into identity-free scalars (e.g., `count <- count + 1`)** inside the active concurrency window. Collapsing two requests into `2` irreversibly discards:

1. **Operand identity**: which source request IDs ($`\text{req\_id}_a, \text{req\_id}_b`$) produced the updates;
2. **Positional coordinates**: node $i$, entity causal coordinates $(e, s)$, and discrete due bucket $b$.

Without these coordinates, a node receiving a retried request cannot distinguish a replay already in `2` from a new request, forcing single-leader serialization or cross-node locks on the write hot path. This protocol follows a two-phase principle:

```math
\text{retain identities and coordinates in the active window (lock-free monotonic propagation and conserved transfer)} \;\xrightarrow{\;\text{local causal-cut sealing and closure}\;}\; \text{reduce and reclaim historical detail per algebraic preconditions}
```

- **Before sealing**: retain request IDs, per-entity `seq`, cumulative directed-edge flux, and bucket IDs so hot-path propagation avoids cross-entity locks.
- **After sealing**: once a bucket closes writes, settles all local replica shards, and collects live-peer acknowledgements, physically drop its payloads and tombstones into an $O(1)$ per-node `gc_watermark[i]` while retaining $O(|E_{\text{active}}|)$ active-entity cursors `known_seq[i][e]` for cross-bucket causal ordering (Basis 4).

---

## 2. Four Algebraic and Protocol Construction Bases

### Basis 1: Monotonic Join-Semilattices vs. Linearizable Mutually Exclusive Arbitration

1. **Queue-layer monotonic join-semilattice $(S, \sqcup)$**: Commutative ($x \sqcup y = y \sqcup x$), associative ($`(x \sqcup y) \sqcup z = x \sqcup (y \sqcup z)`$), and idempotent ($x \sqcup x = x$) propagation converges monotonically without central locks:
   - Cancellation-intent tombstones: $`\text{tombstones}[i] \leftarrow \text{tombstones}[i] \cup \{m\}`$ (intent only, not final arbitration);
   - Local settled set: $`\text{settled\_msgs}[i] \leftarrow \text{settled\_msgs}[i] \cup \{m\}`$;
   - Per-entity settlement cursor: $`\text{known\_seq}[i][e] \leftarrow \max(\text{known\_seq}[i][e], s)`$.

   Temporary node offline, packet loss, or network partition affects only local observability: monotonic absorption ($\sqcup$) and cumulative directed-edge flux preserve the global invariants and self-heal once connectivity returns, without a write quorum or premature write-off of in-flight state.
2. **Mutually exclusive terminal-state arbitration at a linearizable `Sink` (not a join-semilattice)**: A task's sink lifecycle is $`\{\text{Pending}, \text{Executed}, \text{Cancelled}\}`$ with $\text{Pending} \prec \text{Executed}$ and $\text{Pending} \prec \text{Cancelled}$, but **$`\text{Executed}`$ and $\text{Cancelled}$ are incomparable absorbing terminals with no least upper bound $\text{Executed} \sqcup \text{Cancelled}$**. When due execution races with cancellation or failover re-dispatch, an uncoordinated join-semilattice cannot decide a unique outcome across a partition; the protocol explicitly relies on a **shared linearizable `Sink`** enforcing generation-fenced conditional atomic transitions (CAS):
   - **Execution admission (`StartExec`)**: Checks caller fence ($`\text{node\_gen}[i] = \text{sink\_gen} \land i \neq \text{sink\_fenced}`$), predecessor barrier, $`\text{sink\_state}[m] = \text{Pending}`$, and no same-message entry in `sink_active`; admits token and increments `node_inflight` (if already terminal, returns `sink_seq[e]` without modifying `sink_active`/`node_inflight`).
   - **Execution completion (`FinishExec`)**: Requires matching token $`\text{req} \in \text{sink\_active}`$ with valid token fence and $`\text{sink\_state}[m] = \text{Pending}`$; transitions to $\text{Executed}$ ($1$ side effect, advances `sink_seq[e]`) and removes token.
   - **Cancellation settlement (`SuppressCancelled` / `IssueCancel`)**: Requires sealed bucket ($`\text{MsgBucket}(m) \le \text{mature\_bucket}`$), valid fence, $`\text{sink\_state}[m] = \text{Pending}`$, no same-message `sink_active` entry, and predecessor settled ($`\text{sink\_seq}[e] \ge \text{MsgSeq}(m) - 1`$); transitions to $\text{Cancelled}$ and advances `sink_seq[e]`.
   - **Absorbing fixed point**: Once $\text{Executed}$ or $\text{Cancelled}$ is reached, late replays neither re-enter `sink_active` nor trigger extra side effects (`sink_effect_count[m] <= 1`).

#### Fixed-Horizon Projection $\pi_W$ (Tier 1, Not a Refinement Theorem)

Model stored state as the three-coordinate product $X = (B, H, E)$: bucket-scoped immutable step facts and revocations ($B$), coalescing witnesses ($H$), and entity progress ($E$). Join by key with set union or deterministic maximum (including tie-breaks), merging monotone cursor components independently. For a common fixed horizon $W$, $\pi_W$ drops keys at buckets $b \le W$ from $B, H$ and is the identity on $E$, yielding the exact join homomorphism $\pi_W(X \sqcup Y) = \pi_W(X) \sqcup \pi_W(Y)$ (every key is either dropped on both sides or joined identically). This governs stored facts only—not execution eligibility, live permit ownership, or mutually exclusive sink outcomes—and requires three invariants:

1. Bind `(entity_id, seq)` to one immutable `due_bucket` across all versions and revocations (otherwise a discarded version could displace a retained winner before projection).
2. Keep a maximum per `(entity_id, coalescing_key, witness_due_bucket)`, never a single cross-bucket maximum, and never destructively rewrite tasks into tombstones during join. At read time, **L1** blocks a stale same-sequence candidate until the winning payload arrives; **L2** derives supersession from a strictly higher active same-key witness at a different sequence; **L3** allows an explicit supersession record to settle with that witness or after sealing. Compare `(coalesce_version, task_id)` lexicographically so pruning one witness never erases another bucket's evidence.
3. Entity cursors have horizon $+\infty$ relative to bucket GC. Retirement in the state field requires explicit close, elapsed TTL, no unsettled work, and `settled_seq >= known_seq`; inactivity alone is insufficient. Tombstone-free retirement cannot distinguish a forgotten entity from a never-seen one if the same entity ID is reused with arbitrary late replay; safe forgetting therefore rests on an explicit non-reuse/new-fork contract (closed entity forks are never reused; new work on the same logical entity opens a new fork/entity generation) paired with local horizon/generation rejection of stale replay packets, with zero global coordination and zero unbounded tombstones.

### Basis 2: Coordinate-Carrying Conservation Laws and Clock-Dependence Boundaries

Total-cap resources maintain discrete conservation over explicit coordinates rather than coordinate-free counters:

- **Spatial monotonic directed-edge flux conservation** (`causal-fields/conservation-field`): Local available quota at node $i$ follows initial endowment $Q_i^0$, local deductions $c_i$, and monotonic edge flux:

  $`\displaystyle a_i = Q_i^0 - c_i + \sum_{k \neq i} \text{recv}_{i \leftarrow k} - \sum_{j \neq i} \text{sent}_{i \to j}, \quad 0 \le \text{recv}_{j \leftarrow i} \le \text{sent}_{i \to j}`$

  In-flight packets correspond to non-negative flux $`\text{sent}_{i \to j} - \text{recv}_{j \leftarrow i} \ge 0`$; loss only freezes transit mass temporarily without inflating total supply.
- **Unit-mass shard ownership conservation** (Field A, `StrictOwnershipConservationInv`): Over unfenced active-epoch nodes $V_{\text{live}}$, every unsettled message obeys:

  $`\displaystyle \text{LiveOwnerMass}(m) + \text{LiveHandoffMass}(m) \le 1`$

  (exactly $1$ when $\text{Pending}$ and all $V_{\text{live}}$ share `sink_gen`), with `+2` backlog hysteresis (`ActiveOwnedCount(i) >= obs_owned[i][j] + 2`; single-hop `handoff_ver` $\in \{0,1\}$ in v0.1).
- **Exact per-generation concurrency permit conservation** (Field B, `StrictPermitConservationInv`): Over valid-generation nodes $V_{\text{valid}}$:

  $`\displaystyle \text{IdleGenPermitSum} + \text{InFlightGenPermitSum} + |\text{sink\_active}| = C_{\max}`$

  This bounds active executions within the checked slices (not an unbounded fault-tolerance claim).
- **Honest clock-dependence boundary**: All three conservation laws above are **completely independent of physical wall clocks**, whereas **delay bucket maturation ($b \ge 1$) in Axiom 4 depends on coarse-grained physical clocks** with cross-node skew strictly smaller than the sealing margin ($|\Delta t_{\text{skew}}| < \Delta_{\text{seal}}$).

### Basis 3: Locally Verifiable Replica-Scoped Causal-Cut Closure

Node $i$ advances `gc_watermark[i]` from $b - 1$ to $b$ only when all three local conditions hold:

1. **Bucket write sealing**: $`b \le \text{mature\_bucket} \land \text{gc\_watermark}[i] = b - 1`$;
2. **Local replica shards settled**: no in-flight handoff/execution for bucket $b$, and all local bucket-$b$ `durable_chunks[i]` are in `settled_msgs[i]` with `owns[i][m]` released;
3. **Live-peer propagation barrier closed**: all bucket-$b$ `SETTLE`/`TOMB` syncs are acknowledged by unfenced target peers (or node $i$ is fenced with no active execution and has collected all replica settlement ACKs).

**Replica-scoped watermark safety (`UnsettledReplicaDurabilityInv`)**: Under $k < N$, `gc_watermark[src] >= b` certifies only shards held by `src`, never non-replica shards $m' \notin R^{-1}(\text{src})$. A catch-up node processing `REJOIN_SYNC` marks $m$ settled only if $m \in \text{pkt.settled}$ or $\text{src} \in R(m) \land \text{MsgBucket}(m) \le \text{pkt.wm}$.

### Basis 4: Controlled Reduction After Sealing and Necessary/Sufficient Preconditions

1. **Queue-field "bucket watermark + active-entity cursor" reduction (formally verified)**:
   - *Bucket dimension ($O(1)$ per node)*: After bucket $b$ closes, payloads, tombstones, and per-message sync slots are physically deleted and compressed into `gc_watermark[i] = b`. Inbound incremental packets (`HANDOFF`, `TOMB`, `SETTLE`) from a fenced sender reply `REJOIN_SYNC` without mutation; from an unfenced sender with $`\text{MsgBucket}(m) \le \text{gc\_watermark}[\text{dst}]`$, `HANDOFF`/`TOMB` ACK without mutating removed buckets, while `SETTLE` clears matching `pending_handoff`, merges `known_seq` via $\max$, and ACKs (`NoZombieResurrectionInv`).
   - *Entity causal dimension ($O(|E_{\text{active}}|)$)*: Active-entity cursors `known_seq[i][e]` persist across bucket GC and merge via $\max$ in `FENCE`/`FENCE_ACK`/`REJOIN_SYNC` (horizon $+\infty$ relative to bucket GC; see [AXIOMS.md](AXIOMS.md) §4 for retirement rules).
2. **Finite-measure zero-intersection / disjointness condition for additive reductions (unverified extension)**:
   For a finite non-negative additive measure ($0 \le \mu(X), \mu(Y) < \infty$), exact additivity $\mu(X \cup Y) = \mu(X) + \mu(Y)$ holds **if and only if $\mu(X \cap Y) = 0$**. When every discrete element carries strictly positive weight (e.g., request cardinality $|X|$ with weight $1 > 0$), this degenerates to strict disjointness $X \cap Y = \emptyset$. Scalarizing a keyed consumed-request set (`Keyed ConsumedSet`, no TLA+ spec) therefore requires two hard preconditions:
   - (a) *Cross-node retry attribution & explicit release credentials*: retrying the same `req_id` across nodes $A$ and $B$ can reserve $1$ unit on each; plain union $S_A \cup S_B$ detects the duplicate later but cannot auto-refund it without deterministic winner attribution (e.g., lowest `(timestamp, node_id)`) and a credential-bound one-time release record;
   - (b) *All-node write sealing*: all $N$ quota-holding nodes (or live post-fence members) must seal window $w$ and pass the maximum client retry period before dropping per-request deduplication tables.

---

## 3. Four-Layer Orthogonal Decomposition of "Causality" and Counterexamples

| Layer | State objects | Responsibility | Corresponding formal properties |
|---|---|---|---|
| **Layer 1: Per-entity causal partial order** | $`(\text{entity\_id}, \text{seq})`$, `known_seq`, `sink_seq` | Strict ordering of state evolution within the same entity; operations across different entities are fully concurrent and commutative | `CausalOrderInv`: until the predecessor $(e, s-1)$ reaches terminal settlement, the successor $(e, s)$ may neither start execution nor be prematurely settled into the cancelled terminal state |
| **Layer 2: Conserved-quantity transport causality** | `handoff_ver`, `permit_sent_seq`, `permit_recv_seq` | Mass conservation and deduplication when shard ownership and concurrent execution permits are transferred between nodes | `StrictOwnershipConservationInv`, `StrictPermitConservationInv`, `DownstreamBoundInv` |
| **Layer 3: Communication echo and barrier causality** | `*_sync = 2`, `probe_sent`, `LocalPermitTurn`, `rx_permit_turn`, `last_permit_turn` | Purely local round-trip acknowledgement, bounding of non-monotonic demand turns with generation-durable turn deduplication, and propagation closure as a precondition for whole-bucket reclamation | `PermitTurnDedupInv`, `NoZombieResurrectionInv`, `EventualSettlement`, `EventualBucketGC` |
| **Layer 4: Generation-fenced terminal-state arbitration** | `sink_gen`, `sink_fenced`, conditional atomic transition $`\text{Pending} \to \{\text{Executed}, \text{Cancelled}\}`$ | Unique terminal-state decision when due execution and cancellation collide, under in-flight admission mutual exclusion, and under re-dispatch after crash/timeout takeover | `SinkActivePendingInv`, `MonotoneSinkLatticeInv` (including `MonotoneSinkExactlyOnceInv`) |

Horizon projection $\pi_W$ preserves Layer 1 cursors, but cannot authorize a Layer 2 transfer, establish Layer 3 delivery, or choose a Layer 4 outcome. For permit yield hysteresis, cold-start observer recovery, and prototype transport/coalescing boundaries across these layers, see [AXIOMS.md](AXIOMS.md) §2 and §4.

### Key Detail: Decoupling Cancellation Intent from Terminal Settlement

In a Layer 1 chain $(e, 1) \to (e, 2)$, if $(e, 2)$ is cancelled while $(e, 1)$ is still pending, queue-layer tombstone recording (`tombstones[r] <- tombstones[r] U {m_2}`) is non-blocking, while sink-layer `Cancelled` settlement (`SuppressCancelled`/`IssueCancel`) must wait for $(e, 1)$ to settle (`EnableCancelBarrier`; otherwise $(e, 2)$ advances `sink_seq = 2` ahead of unsettled $(e, 1)$, reproduced by [CausalQueueField_Neg_NoCancelBarrier.cfg](formal/CausalQueueField_Neg_NoCancelBarrier.cfg)).

### Cross-Layer Misuse Counterexample: Out-of-Band Channel

**Never rely on Layer 3 internal sync order as Layer 1 cross-request causal order.** If a client submits $m_1$ to node $A$ and, upon response, submits a dependent $m_2$ to node $B$ via an external channel while $A \to B$ sync is delayed, assigning $m_1$ and $m_2$ to distinct `entity_id`s ($e_1 \neq e_2$) allows $B$ to execute $m_2$ before $m_1$ settles. Any cross-boundary ordering dependency must share the same `entity_id` with increasing `seq` (or carry an explicit predecessor settlement credential) so `CausalReadyLocal` and `sink_seq` enforce ordering deterministically.

---

## 4. Unified State Evolution and Unverified Extension Ideas

### 1. Algebraic Isomorphism of Incremental vs. Catch-Up Sync and Its Boundary

In the verified sublayers (tombstones, settled sets, causal cursors), node state is "sealed `gc_watermark` + `known_seq` vector + active-bucket monotonic sets", so incremental (`TOMB`, `SETTLE`) and catch-up (`REJOIN_SYNC`) packets share one idempotent merge rule. Conversely, **active shard ownership (`owns`) and per-generation permits (`local_permit`) are not uncoordinated join-semilattices across failover**: `TimeoutFencePeer` advances `sink_gen` at the linearizable `Sink` to revoke old-generation rights, and the fenced node zeroes old ownership/permits upon learning `fenced_self = TRUE` via sink rejection or `REJOIN_SYNC`.

### 2. Unverified Theoretical Extension Ideas (Unverified Explorations)

> **Boundary statement**: The following two algebraic discussions have **no TLA+ specification or engineering code in this repository** and are not claimed as verified capabilities.

1. **Associative statistical semiring reduction over sealed disjoint intervals**: For a finite numeric stream $`(\text{source\_id}, \text{bucket\_id}, \text{seq}, t, x)`$, after active-bucket deduplication by $`(\text{source\_id}, \text{seq})`$ and bucket sealing guarantee disjoint finite sets ($A \cap B = \emptyset$), and both in-bucket reduction and merge $\oplus$ break first/last ties via lexicographic total order $`k = (t, \text{source\_id}, \text{seq})`$, each bucket reduces to a fixed-length tuple $\Sigma = (n, \sum x, \sum x^2, \min x, \max x, k_{\text{first}}, x_{\text{first}}, k_{\text{last}}, x_{\text{last}})$ (plus optional outlier list). Because $n = |A| < \infty$ carries strictly positive unit weight (for general finite non-negative $\mu$, exact additivity holds iff $\mu(A \cap B) = 0$), $\Sigma(A \cup B) = \Sigma(A) \oplus \Sigma(B)$ holds component-wise iff $A \cap B = \emptyset$; before deduplication and sealing, $n$ (and $\sum x, \sum x^2$ for $x \neq 0$) is non-idempotent and must not be merged early.
2. **Window-based deterministic tie-breaking with explicit pending finality**: Competitive state machines that return "Pending Finality" during an open window can apply a pure deterministic ordering rule to the sealed intent set after live-quorum window closure to pick a unique winner—respecting CAP/FLP by trading immediate cross-partition finality for lock-free acceptance writes.

---

## 5. Non-Applicable Boundaries and Domain-Agnostic Integration Contract

### 1. Physical and Engineering Boundaries

1. **Instantaneous irrevocable partition side effects or global cross-entity total order**: Violates Axiom 2 commutativity and partition conservation; use a single-leader sequencer or synchronous consensus log.
2. **Slow-node GC frontier stall trade-off**: A contiguous GC frontier waiting on unfenced membership lets a slow member stall reclamation and grow retained storage without gating writes; timeout fencing removes that dependency while remaining members still close the prefix.
3. **Information-theoretically non-mergeable summaries & ad-hoc multi-table joins**: Exact `COUNT(DISTINCT elem_id)`, exact arbitrary quantiles, and unaligned cross-entity joins have no sublinear exact fixed-length summary and lie outside this model.
4. **High-frequency non-monotonic multi-field random overwrites**: Better served directly by a standard transactional relational store than forced semilattice decomposition.
5. **Single hot `entity_id` serial throughput ceiling**: Same-entity sequential settlement caps throughput at $1 / L_{\text{sink}}$ (e.g., $200\text{ ops/s}$ at $L_{\text{sink}} = 5\text{ ms}$); split hotspots via Sub-Entity Sharding into $K$ independent sub-entity keys.
6. **Pre-propagation durability and model scope**: There is no storage-layer cross-replica write quorum (a lone copy lost before peer propagation is an explicit physical boundary). Formal verification assumes a linearizable `Sink`, contiguous entity sequences, bounded clock skew for bucket sealing, finite wire/fault budgets, and weak fairness; for sink space costs ($O(1)$ per retained bucket fence + $O(|E_{\text{active}}|)$ unretired entity cursors) and detailed model–prototype differences, see [AXIOMS.md](AXIOMS.md) §4. Bounded `TLC2` checks cover finite configured slices only: the formal model has a single global epoch switch ($\text{gen} \in \{0,1\}$) and one fault candidate; weak fairness on overall progress actions does not bound per-requester waiting under continuously replenished heterogeneous demand; in the `PermitSurplusHysteresis` slice the work-quantum and surplus yield branches overlap, while the `Healthy` slice contains a hand-derivable surplus-only path not recorded as a reachability witness; and matching state-space statistics across checks are agreement of statistics, not state-graph isomorphism, edge-by-edge equivalence, or a formal refinement proof.

### 2. Domain-Agnostic Integration Contract and Abstract State-Flow Illustration

Upper-layer state machines declare three domain-agnostic contracts:

1. **Minimal causal-closure key `entity_id` and predecessor-closed contiguous `seq`**: Share an `entity_id` iff strict ordering is required (never collapse all tasks into one key or split out-of-band dependencies across keys). Sequence numbers increase contiguously `1, 2, ...` from `0` (after snapshot truncation, durably initialize `base_seq[e]` at the sink and replicas before admitting `base_seq[e] + 1`).
2. **Source-generated immutable idempotency key `msg_id / req_id`**: Generated at the source and unchanged across all timeout retries.
3. **Linearizable downstream `Sink` with generation fence and conditional atomic terminal-state table (CAS)**: Validates takeover generation fences and enforces mutually exclusive absorbing terminals per task.

#### Abstract State-Flow Illustration: Bounded Quota Reservation + Main Chain & Cancellable Delay Timer

1. **Local quota reservation (quota conservation field)**: Reserve $1$ unit locally using source `req_id`; couple with queue publication via a local atomic Outbox (or shared WAL).
2. **Decoupled main chain and timer sub-key (leaderless $k=2$ replicas)**: Publish main-chain work under `entity_id = e` as `(e, seq = 1, b = 0)` and timeout check under an independent sub-key `entity_id = e#timer` as `(e#timer, seq = 1, b = b_due)`. *Why decouple*: placing the delay task on the main chain as `(e, seq = 2, b = b_due)` would block immediate `(e, seq = 3, b = 0)` until $b_{\text{due}} \le \text{mature\_bucket}$ even if cancelled early.
3. **Completion before maturity (silent tombstone suppression)**: When `(e, seq = 2, b = 0)` transitions $e$ to `Completed` before $b_{\text{due}}$ matures, write `TOMB` to `e#timer`'s $k$ replicas. At maturity, `SuppressCancelled` settles the timer locally with zero permit consumption and zero downstream side effects, followed by whole-bucket GC.
4. **Race at maturity boundary (linearizable `Sink` CAS)**: If main-chain completion and `e#timer` execution collide at $b_{\text{due}}$, the sink atomically transitions `Pending -> Completed` or `Pending -> Expired`: whichever wins makes the loser a no-op (or triggers a credential-bound quota release on `Expired`).
5. **Concentrated due-time smoothing ($C_{\max}$ permit field)**: Mass uncancelled due tasks in $b_{\text{due}}$ drain smoothly at permit turnover rate under the hard bound $`|\text{sink\_active}| \le C_{\max}`$.
