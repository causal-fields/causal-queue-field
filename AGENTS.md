**English** | [简体中文](docs/zh-CN/AGENTS.md)

# Repository Engineering and Documentation Guidelines

This file governs all formal specifications, verification configurations, recorded verification output, and technical documentation in this repository.

## 1. Documentation Honesty and Claim Boundaries

- Do not write generalized comparisons, replacement claims, or promotional statements of the form "replaces a specific commercial/open-source middleware, message queue, job scheduler, or database". State only, and objectively, this repository's formal model, protocol mechanisms, preconditions, verified scope, and known limitations.
- Use restrained, precise distributed-systems engineering terminology throughout. Do not conflate concepts (for example, calling mutually exclusive terminal-state arbitration "join-semilattice convergence", or abbreviating a cursor overhead bounded by the active-entity population as unconditional constant overhead), and do not extrapolate conclusions from a bounded formal model into unbounded production performance figures.
- Storage engines, network transport, or other implementation details not yet built in this repository must be explicitly labeled as an "engineering design proposal" or an "unimplemented boundary", and must not be described as delivered system capabilities that have completed end-to-end measurement.
- Every precondition (such as a linearizable downstream arbitration sink, a bounded clock-skew window, or a durable-flush ordering assumption), together with known degradations and failure boundaries, must be disclosed honestly and collectively in a prominent place in the documentation.

## 2. Domain-Agnostic Constraints

- Theoretical exposition, axiom definitions, TLA+ specification comments, and core documents must remain fully domain-agnostic and consistently use general distributed-systems and concurrency-control terminology: entity identifier (`entity_id`), per-entity monotonic causal sequence number (`seq`), request idempotency key (`req_id`), immutable payload chunk (`chunk`), discrete due-time bucket (`bucket`), monotonic cancellation tombstone (`tombstone`), shard execution ownership (`owns`), concurrent execution permit (`permit`), takeover generation fence (`gen`), and linearizable idempotent sink (`sink`).
- Do not tie theoretical derivations, axiom specifications, or explanatory documents to any specific business domain (such as orders, cancellations, payments, or other concrete transaction or vertical-industry workflows). All workflow examples are described in terms of abstract state machines, per-entity causal sequences, and resource-permit flows.

## 3. Evidence Tiers and Verify-Before-Write Principle

- Strictly distinguish the following four evidence tiers; never mix them or claim a higher tier than achieved:
  1. Mathematical derivation and algebraic property analysis;
  2. Bounded exhaustive formal verification (official `SANY2` syntax checking and `TLC2` full state-space model checking);
  3. Bounded-depth random trace sampling (official `TLC2 -simulate` multi-trace checking);
  4. Independent benchmark measurements of external or companion prototypes (when citing measured data from a companion repository, explicitly state the source repository, the test boundary, and the division of responsibilities).
- All state counts, distinct-state counts, search depths, sampled trace counts, counterexample lengths, and exit codes must first come from an actual run recorded in `results/tlc_verification.txt`, and only then be synchronized one-to-one into the documentation. Reporting results before verification, or filling them in from estimates, is strictly prohibited.
- Matching statistics between different checkers or slices may only be described as matching statistics; without a state-by-state, transition-by-transition isomorphism proof, they must not be claimed as strict state-graph equivalence.

## 4. Formal Model and Configuration Matrix Discipline

- `formal/CausalQueueField.tla` and the documentation must stay aligned on assumptions: the bounded generation space, the single-node fault budget ($N=3, k=2, f=1$), the quiesce-and-drain takeover or lease-fencing precondition, zero state peeking (Zero-Oracle), and pure weak fairness (`WF_vars`, zero `CONSTRAINT` pruning, zero `SF_vars` strong-fairness patches) must all be stated honestly.
- Every core protocol protection mechanism (whole-bucket GC watermark filtering `EnableSafeGC`, entity execution causal barrier `EnableCausalBarrier`, cancellation-settlement causal barrier `EnableCancelBarrier`, timeout fencing takeover with permit reclamation `EnableTakeover`, concurrent permit conservation `EnablePermitConservation`, receiver-side permit turn deduplication `EnablePermitTurnDedup`, sink `StartExec` pending-state and in-flight mutual-exclusion admission guard `EnableStartExecGuard`, permit surplus/quantum yield hysteresis `EnablePermitHysteresis`, and cold-start observer write/GC guard `EnableObserverGuard`) must have a negative-control `.cfg` produced by a strict "single-boolean-switch flip", ensuring that turning off any one protection switch lets `TLC2` automatically reproduce the expected counterexample, thereby ruling out vacuously true invariants.

## 5. Privacy and Publication Safety Redlines

- Before committing specifications, configurations, verification logs, or documentation, run a full-text scan and confirm zero matches for: personal local absolute paths, private email addresses or real names, internal organization/project/host aliases, private-network IP addresses, and any keys, tokens, or credentials.
- Guidelines, reproduction commands, and documentation in this repository must remain toolchain-agnostic, referencing only standard public tools (such as `java`, `tla2tools.jar`, and `git`), and must not include private development-environment details or the names of specific private agents/platforms.

## 6. Pure Field-Theory Anti-Degeneration Redlines

Formal specifications, protocol extensions, and reference documentation must not introduce disguised coordination drift or mask physical boundaries behind ad-hoc control patches. The following regressions are strictly prohibited:

1. **No leader election or deterministic single-takeover-owner selection**: Failure takeover and recovery must remain leaderless and symmetric, arbitrated exclusively by monotonic per-bucket / per-slot fencing and single-outcome idempotency at the linearizable sink.
2. **No storage-layer cross-replica write/persistence quorum gates**: Unreplicated single-node crash loss prior to peer propagation is an explicit physical boundary and must be disclosed honestly rather than masked by quorum write coordination.
3. **No unwired or test-only lifecycle mechanisms**: Do not introduce dead write-token leases, unexercised write-generation fences, or disconnected protocol flags that are not exercised on end-to-end protocol paths.
4. **No mixing entity-scoped monotonic state into bucket-scoped horizon projection (`pi_W`)**: Keep entity-scoped causal progress strictly separate from bucket-scoped watermark GC (`pi_W`); do not embed resident exception tables, Pareto skylines, eager destructive task-to-tombstone mutation during join, or $O(N^2)$ derived side-tables.
5. **No hiding physical or state-size boundaries behind coordinator patches**: State costs (such as per-unclosed-entity settled sequence counters) and bounded-synchrony / fault-budget limits must be stated explicitly rather than hidden behind unbounded outcome histories or implicit global coordinators.
