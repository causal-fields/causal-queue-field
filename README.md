**English** | [简体中文](README.zh-CN.md)

# Causal Queue & Delay Field (v0.1)

Formal specification, algebraic boundary derivations, and official Java `SANY2` / `TLC2` model-checking records for a distributed causal queue and revocable time-bucket delay scheduling protocol over asynchronous networks. This repository follows [AGENTS.md](AGENTS.md), keeps domain-agnostic terminology, and explicitly distinguishes each evidence tier.

## Protocol Mechanism Overview

For complete axiom definitions, shared and slice-specific invariants, the authoritative 23-entry verification matrix, and model–prototype consistency details, see **[AXIOMS.md](AXIOMS.md)**; for algebraic reduction conditions, the four orthogonal causal layers, and non-applicable counterexamples, see **[THEORY.md](THEORY.md)**:

1. **Axiom 1 (Leaderless $k$-replica immutable persistence and replica-scoped safe catch-up)**: Under $N = 3, k = 2$, the pigeonhole principle tolerates $f = k - 1 = 1$ simultaneous crash or permanent false-positive fence per replica set $R(m)$ (`UnsettledReplicaDurabilityInv`; the single-epoch v0.1 model with $`\text{gen} \in \{0,1\}`$ bounds the global candidate set to `|CrashableNodes| <= 1`). Catch-up is strictly replica-scoped so a non-replica watermark never deletes unsettled payloads. `Init` begins after both replicas exist; local flush-before-send protects local recovery only, with no storage-layer cross-replica write quorum (a lone copy lost before propagation is an explicit physical boundary).
2. **Axiom 2 (Per-entity causal partial order and dual-path predecessor barrier)**: Given predecessor-closed contiguous sequence numbers from $1$ per `entity_id`, tasks within the same entity settle downstream execution or cancellation strictly in order (`CausalOrderInv`), while distinct entities commute concurrently; active-entity cursors `known_seq` survive whole-bucket GC and propagate via fence/catch-up packets.
3. **Axiom 3 (Dual conservation fields and generation-fenced arbitration at a linearizable sink)**:
   - **Field A (unit-mass shard ownership)**: Asynchronous single-hop ownership handoff uses a discrete backlog-difference threshold ($\ge 2$) (`StrictOwnershipConservationInv`). Zero-oracle probing triggers generation-fenced takeover backed by a **linearizable downstream `Sink`** enforcing mutually exclusive in-flight admission (`SinkActivePendingInv`) and conditional atomic terminal transitions (`Pending -> Executed | Cancelled`, `MonotoneSinkLatticeInv`).
   - **Field B (per-generation $C_{\max}$ concurrency permits)**: `StrictPermitConservationInv` conserves idle, in-transit, and active permits. A provider yields an idle permit (`local_permit > node_inflight`) to an observed requester on surplus $L_i > R_i$ or after completing a work quantum $Q \ge 1$ under contention (`EnablePermitHysteresis`), with generation-durable receiver-side turn deduplication (`PermitTurnDedupInv`) retained across same-generation provider restarts.
4. **Axiom 4 (Monotonic tombstones, whole-bucket GC, and cold-start observer recovery)**: Cancellation intent records immediately via set union $\cup$, while terminal settlement waits for bucket sealing (`mature_bucket`, bounded clock skew) and predecessor settlement (`ZeroFaultCancelSuppressionInv`). Once sealed and acknowledged, whole-bucket GC reclaims payloads and tombstones into an $O(1)$ per-node `gc_watermark` (`NoZombieResurrectionInv`), while unretired entity cursors remain $O(|E_{\text{active}}|)$ and do not rely on unbounded terminal history. Cold-starting nodes enter `ColdStartObserver` (writes/GC blocked) and recover via peer-to-peer `RECOVERY_SYNC_REQ` / `RECOVERY_SYNC_SNAP` without requiring a prior timeout fence. For differences between this bounded TLA+ model and the companion C++20 prototype, see [AXIOMS.md](AXIOMS.md) §4.

## Evidence Tiers and Boundaries

| Evidence tier | Coverage | Current verification status and boundary |
|---|---|---|
| **Tier 1: Mathematical derivation** | Algebraic join-semilattice and fixed-horizon projection $\pi_W$ laws | Necessary and sufficient conditions in [THEORY.md](THEORY.md); not model-checked. |
| **Tier 2: Bounded exhaustive verification** (this repository) | $N=3, k=2, f=1$, single generation change $\text{gen} \in \{0,1\}$, `Cardinality(CrashableNodes) <= 1`, pure `WF_vars`, zero external `CONSTRAINT` pruning | Official Java `SANY2` + `TLC2` (`-lncheck final`): **10 positive exhaustive slices** (`10,338,184` generated / `2,255,376` distinct states, `exit=0`) + **9 single-boolean-switch-flip negative controls** reproducing expected counterexamples. See authoritative 23-entry matrix and `Neg_NoPermitHysteresis` sensitivity notes in [AXIOMS.md](AXIOMS.md) §3.2 and raw logs in [results/tlc_verification.txt](results/tlc_verification.txt). |
| **Tier 3: Bounded-depth random trace sampling** (this repository) | Combined 4-message multi-fault model (`CMax=2`, cross-bucket causal chain, 2 cancellable tasks, drops/dups/crash-restart) and 3-message two-bucket `NEED_PERMIT` turn dedup | Official `TLC2 -workers 5 -depth 100 -simulate num=5000`: **3 configurations**, **75,000 traces** (`depth <= 100`, `10,779,795` states checked, zero violations; no claim that every trace reaches terminal quiescence). See [AXIOMS.md](AXIOMS.md) §3.2 and [results/tlc_verification.txt](results/tlc_verification.txt). |
| **Tier 4: Companion runtime prototypes** (external repositories) | C++20 queue/field engine prototype and separate resource-quota conservation field prototype | [causal-fields/field-engine](https://github.com/causal-fields/field-engine) (unit tests, sanitizers, single-host multi-process POSIX UDP fault injection; **no machine-checked refinement proof** from this TLA+ model) and [causal-fields/conservation-field](https://github.com/causal-fields/conservation-field) (separate quota-field subsystem; cross-system integration requires a local atomic Outbox or shared WAL). |

**Unverified theoretical extensions and unimplemented items (outside Tiers 1–4)**: This repository delivers no production storage or network transport code; `Keyed ConsumedSet` seal-then-scalarize, disjoint-interval statistical semiring reduction, and window-pending finality tie-breaking ([THEORY.md](THEORY.md) §2 Basis 4 and §4.2) state algebraic preconditions only, with no TLA+ spec or code.

**Boundary notes**: Temporary node offline, packet loss, or network partition affects only local observability; monotonic absorption and cumulative flux preserve global invariants and self-heal after recovery without a write quorum or premature write-off. Safe entity forgetting requires an explicit non-reuse/new-fork contract plus local horizon/generation rejection of stale replay (zero global coordination, zero unbounded tombstones). For finite-slice limits, the overlapping yield branches in `PermitSurplusHysteresis`, weak-fairness starvation boundaries, and why statistics agreement is not graph isomorphism or a refinement proof, see [AXIOMS.md](AXIOMS.md) §4.

## Repository Layout

- [AGENTS.md](AGENTS.md): repository engineering guidelines, documentation honesty boundaries, domain-agnostic terminology, evidence tiers, and privacy/anti-degeneration rules.
- [AXIOMS.md](AXIOMS.md): the four core axioms, shared and slice-specific invariants with conditional-gating notes, three liveness properties, the authoritative 23-entry `SANY2` / `TLC2` verification matrix, and model–prototype consistency boundaries.
- [THEORY.md](THEORY.md): algebraic construction bases, join-semilattice vs. mutually exclusive arbitration boundaries, four-layer orthogonal causality, non-applicable counterexamples, and domain-agnostic integration contracts.
- [formal/CausalQueueField.tla](formal/CausalQueueField.tla): protocol-level TLA+ specification (zero oracle, zero external `CONSTRAINT`, pure `WF_vars`).
- [formal/](formal/): 22 model-checking `.cfg` files (10 positive exhaustive slices + 9 single-switch negative controls + 3 bounded-depth random trace sampling configs).
- [results/tlc_verification.txt](results/tlc_verification.txt): redacted raw records and exit codes for all 23 official Java `SANY2` and `TLC2` verification runs (plus supplementary hysteresis sensitivity runs).
- [README.zh-CN.md](README.zh-CN.md) and [docs/zh-CN/](docs/zh-CN/): Simplified Chinese translations of this README, [AGENTS.md](docs/zh-CN/AGENTS.md), [AXIOMS.md](docs/zh-CN/AXIOMS.md), and [THEORY.md](docs/zh-CN/THEORY.md).

## Reproducing the Experiments (Official Java SANY2 / TLC2)

Use the official `tla2tools.jar` identified by SHA-256 in [results/tlc_verification.txt](results/tlc_verification.txt) and run from the repository root. `-lncheck final` checks liveness after BFS. Negative controls intentionally return nonzero; run each command separately (sampling totals may vary).

```sh
java -cp tla2tools.jar tla2sany.SANY formal/CausalQueueField.tla

# Exhaustive slices (10)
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

# Single-switch negative controls (9)
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 1 -config formal/CausalQueueField_Neg_NoGCWatermark.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 1 -config formal/CausalQueueField_Neg_NoCausalBarrier.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 1 -config formal/CausalQueueField_Neg_NoCancelBarrier.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 1 -config formal/CausalQueueField_Neg_NoTakeover.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 1 -config formal/CausalQueueField_Neg_NoPermitConservation.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 1 -config formal/CausalQueueField_Neg_NoPermitTurnDedup.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 1 -config formal/CausalQueueField_Neg_NoStartExecGuard.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 1 -config formal/CausalQueueField_Neg_NoPermitHysteresis.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -lncheck final -workers 1 -config formal/CausalQueueField_Neg_NoObserverGuard.cfg formal/CausalQueueField.tla

# Bounded-depth simulation (3)
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -workers 5 -depth 100 -simulate num=5000 -config formal/CausalQueueField_CombinedSim.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -workers 5 -depth 100 -simulate num=5000 -config formal/CausalQueueField_CombinedSim_Node2.cfg formal/CausalQueueField.tla
java -XX:+UseParallelGC -Xmx2304m -cp tla2tools.jar tlc2.TLC -workers 5 -depth 100 -simulate num=5000 -config formal/CausalQueueField_PermitTurnDedup_Sim.cfg formal/CausalQueueField.tla
```
