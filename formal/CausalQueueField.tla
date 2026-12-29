------------------------- MODULE CausalQueueField -------------------------
(***************************************************************************)
(* Protocol-Level TLA+ Specification of the Causal Queue & Delay Field     *)
(* (v0.1, Domain-Agnostic Formal Model):                                   *)
(*                                                                         *)
(*   Axiom 1: Leaderless k-Replica Immutable Durability (|R(m)| = k = 2    *)
(*            across N = 3 nodes, tolerating f = k - 1 = 1 permanent crash *)
(*            with zero leader election and zero write lock).              *)
(*   Axiom 2: Per-Entity Causal Partial Order (entity, seq), settling seq  *)
(*            (both execution and cancel settlement) only after seq - 1    *)
(*            reaches terminal settlement.                                 *)
(*   Axiom 3: Dual Conservation Fields:                                    *)
(*            - Field A: Mass-1 Chunk Ownership Field with discrete        *)
(*              backlog-gradient hysteresis (zero ping-pong, zero global   *)
(*              stop-the-world rebalance) + Generation-Fenced Takeover     *)
(*              paired with a Linearizable Downstream Sink performing      *)
(*              conditional atomic terminal arbitration.                   *)
(*            - Field B: Generation-Scoped Scalar Downstream Permit Field  *)
(*              (exact C_max permit conservation across active generation  *)
(*              local idle slots, in-flight transfers, and active sink     *)
(*              executions, preserving concurrency cap <= C_max).          *)
(*   Axiom 4: Monotone Cancel-Intent Tombstone + Safe Whole-Bucket GC      *)
(*            (whole-bucket payload and tombstone reclamation via monotone *)
(*            gc_watermark[i] after bucket write-cutoff and live-replica   *)
(*            settlement closure, with O(|Entities|) active causal cursors *)
(*            and zero zombie resurrection under late wire duplicates).    *)
(*                                                                         *)
(* Strict Formal Discipline:                                               *)
(*   - Zero Oracles: Every node decision inspects ONLY its own local state *)
(*     and received wire packets or direct Sink RPC responses (never       *)
(*     peeking at peer local state or alive[j]).                           *)
(*   - Zero CONSTRAINT Distortion: All finite model bounds live inside     *)
(*     Next action guards so pure WF_vars ENABLED semantics match TLC2.    *)
(*   - Pure Weak Fairness (WF_vars): Zero SF_vars fairness patches.        *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS
    Nodes,                      \* Cluster node IDs, e.g., {1, 2, 3}
    Msgs,                       \* Active message IDs, subset of {1, 2, 3, 4}
    CancellableMsgs,            \* Messages eligible for client Cancel(b, m)
    CrashableNodes,             \* Candidate nodes eligible for CrashNode / TimeoutFencePeer
    CMax,                       \* Conserved downstream concurrency cap C_max
    MaxBucket,                  \* Highest bucket index (0 = immediate, 1 = delayed)
    InitPermitNode,             \* Initial holder of CMax conserved permits
    MaxInFlight,                \* Self-contained wire-set capacity bound
    MaxDrops,                   \* Adversarial packet-drop budget
    MaxDups,                    \* Adversarial packet-duplicate budget
    MaxCrashes,                 \* Adversarial node-crash budget
    MaxReboots,                 \* Node reboot budget
    EnableFaults,               \* Master switch for Drops / Dups / Crashes / Reboots
    EnableTakeover,             \* Switch for Axiom 3 Takeover & Permit Reclamation
    EnableCausalBarrier,        \* Switch for Axiom 2 Per-Entity Execution Causal Barrier
    EnableCancelBarrier,        \* Switch for Axiom 2+4 Cancel Predecessor Causal Barrier
    EnablePermitConservation,   \* Switch for Axiom 3B Downstream Permit Field
    EnablePermitTurnDedup,      \* Switch for Axiom 3B Receiver-Side Permit-Turn Deduplication
    EnablePermitHysteresis, PermitYieldQuantum,
    EnableObserverGuard, ColdRestartNodes,
    EnableStartExecGuard,       \* Switch for Axiom 3A+4 Sink Pending & Active-Exclusivity Guard
    EnableSafeGC                \* Switch for Axiom 4 Safe Whole-Bucket GC Watermark

ASSUME
    /\ Nodes = {1, 2, 3}
    /\ Msgs \subseteq {1, 2, 3, 4}
    /\ Msgs /= {}
    /\ CancellableMsgs \subseteq Msgs
    /\ CrashableNodes \subseteq Nodes
    /\ Cardinality(CrashableNodes) <= 1
    /\ InitPermitNode \in Nodes
    /\ CMax \in 1..3
    /\ MaxBucket \in 0..1
    /\ MaxInFlight >= 3
    /\ MaxDrops \in Nat
    /\ MaxDups \in Nat
    /\ MaxCrashes \in 0..1
    /\ MaxReboots \in 0..1
    /\ EnableFaults \in BOOLEAN
    /\ EnableTakeover \in BOOLEAN
    /\ EnableCausalBarrier \in BOOLEAN
    /\ EnableCancelBarrier \in BOOLEAN
    /\ EnablePermitConservation \in BOOLEAN
    /\ EnablePermitTurnDedup \in BOOLEAN
    /\ EnablePermitHysteresis \in BOOLEAN
    /\ PermitYieldQuantum \in Nat
    /\ EnableObserverGuard \in BOOLEAN
    /\ ColdRestartNodes \subseteq CrashableNodes
    /\ EnableStartExecGuard \in BOOLEAN
    /\ EnableSafeGC \in BOOLEAN

-----------------------------------------------------------------------------
(* Static Message & Bucket Catalog (k = 2 Replicas on N = 3 Nodes)         *)

Buckets == 0..MaxBucket
Entities == {1, 2, 3}
MaxPermitSeq == IF Cardinality(Msgs) > 3 THEN Cardinality(Msgs) ELSE 2
MaxPermitTurn == MaxReboots + (6 * MaxPermitSeq)

\* Domain-agnostic finite task catalog:
\*   Msg 1: (entity=1, seq=1, bucket=0,         R={1,2}, init_owner=1)
\*   Msg 2: (entity=1, seq=2, bucket=MaxBucket, R={2,3}, init_owner=2) -- causal successor of Msg 1
\*          (same-bucket when MaxBucket=0; cross-bucket delayed task when MaxBucket=1)
\*   Msg 3: (entity=2, seq=1, bucket=0,         R={1,3}, init_owner=1) -- independent entity, triggers 1 -> 3 handoff
\*   Msg 4: (entity=3, seq=1, bucket=MaxBucket, R={2,3}, init_owner=2) -- independent delayed task
MsgEntity(m) ==
    IF m = 1 THEN 1
    ELSE IF m = 2 THEN 1
    ELSE IF m = 3 THEN 2
    ELSE 3

MsgSeq(m) ==
    IF m = 2 THEN 2 ELSE 1

\* Ingress causal-closure precondition: because initial causal settlement cursors start at
\* known_seq[i][e] = 0 and sink_seq[e] = 0, every active message in Msgs with MsgSeq(m) > 1
\* must have its immediate per-entity predecessor (MsgEntity(m), MsgSeq(m) - 1) present in Msgs.
ASSUME
    \A m \in Msgs :
        (MsgSeq(m) > 1) =>
            \E p \in Msgs :
                /\ MsgEntity(p) = MsgEntity(m)
                /\ MsgSeq(p) = MsgSeq(m) - 1

MsgBucket(m) ==
    IF m \in {2, 4} THEN MaxBucket ELSE 0

MsgReplicas(m) ==
    IF m = 1 THEN {1, 2}
    ELSE IF m = 2 THEN {2, 3}
    ELSE IF m = 3 THEN {1, 3}
    ELSE {2, 3}

MsgInitOwner(m) ==
    IF m \in {1, 3} THEN 1 ELSE 2

\* Deterministic routing targets for settlement notice of message m from node i:
\*   (a) replica peers of m, and (b) replica peers of causal successor (entity, seq + 1).
SettleTargets(i, m) ==
    {j \in Nodes \ {i} :
        \/ j \in MsgReplicas(m)
        \/ \E m2 \in Msgs :
            /\ MsgEntity(m2) = MsgEntity(m)
            /\ MsgSeq(m2) = MsgSeq(m) + 1
            /\ j \in MsgReplicas(m2)}

Max(a, b) == IF a >= b THEN a ELSE b

NoHandoff == [active |-> FALSE, dst |-> 0, msg |-> 0, ver |-> 0]
NoPermitXfer == [active |-> FALSE, dst |-> 0, gen |-> 0, seq |-> 0]

-----------------------------------------------------------------------------
VARIABLES
    \* 1. Chunk, Tombstone, Causal Cursor & Whole-Bucket GC State (8)
    durable_chunks,         \* durable_chunks[i] \subseteq Msgs (physically unlinked on GC)
    tombstones,             \* tombstones[i] \subseteq Msgs (physically unlinked on GC)
    settled_msgs,           \* settled_msgs[i] \subseteq Msgs (physically unlinked on GC)
    owns,                   \* owns[i][m] \in BOOLEAN (active Mass-1 chunk ownership)
    handoff_ver,            \* handoff_ver[i][m] \in 0..1 (reset to 0 on Whole-Bucket GC)
    pending_handoff,        \* pending_handoff[i]: unacked durable handoff record
    gc_watermark,           \* gc_watermark[i] \in (-1)..MaxBucket (monotone whole-bucket GC watermark)
    known_seq,              \* known_seq[i][e] \in 0..2 (per-entity causal settlement cursor)

    \* 2. Generation-Scoped Scalar Downstream Permit Field State (8)
    node_gen,               \* node_gen[i] \in 0..1 (local permit/takeover fence generation)
    local_permit,           \* local_permit[i] \in 0..CMax (conserved permits held by node i)
    node_inflight,          \* node_inflight[i] \in 0..CMax (active dispatches from node i)
    permit_sent_seq,        \* permit_sent_seq[i][j] \in 0..MaxPermitSeq
    permit_recv_seq,        \* permit_recv_seq[i][j] \in 0..MaxPermitSeq
    pending_permit,         \* pending_permit[i]: unacked durable permit transfer record
    exec_since_grant,       \* saturated local completions since last fresh grant
    last_permit_turn,       \* last_permit_turn[i][j] \in (-1)..MaxPermitTurn (last demand turn served by i -> j)

    \* 3. Node Lifecycle & Pure-Local Peer Observation / Ack State (14)
    observer_mode,          \* cold reboot awaiting replica recovery
    alive,                  \* alive[i] \in BOOLEAN (NEVER read by peer j /= i)
    healing,                \* healing[i] \in BOOLEAN (post-reboot local recovery barrier)
    fenced_self,            \* fenced_self[i] \in BOOLEAN (local record that node i was fenced)
    node_epoch,             \* node_epoch[i] \in 0..MaxReboots (durable reboot epoch)
    obs_owned,              \* obs_owned[i][j] \in 0..4 (cached active chunk count of peer j)
    obs_ready,              \* obs_ready[i][j] \in BOOLEAN (generation-scoped durable demand flag of peer j)
    rx_permit_turn,         \* rx_permit_turn[i][j] \in (-1)..MaxPermitTurn (generation-scoped durable demand-turn watermark of peer j)
    need_sync,              \* need_sync[i][j] \in 0..2 (0=unsent, 1=sent, 2=acked)
    settle_sync,            \* settle_sync[i][j][m] \in 0..2 (0=need_send, 1=sent, 2=acked/idle)
    tomb_sync,              \* tomb_sync[i][j][m] \in 0..2 (0=need_send, 1=sent, 2=acked/idle)
    probe_sent,             \* probe_sent[i][j] \in BOOLEAN (local suspect probe timer state)
    peer_fenced,            \* peer_fenced[i][j] \in BOOLEAN (local record of fenced peer)
    fence_sync,             \* fence_sync[i][j] \in 0..2 (0=need_send, 1=sent, 2=acked/idle)

    \* 4. Linearizable Downstream Sink Arbitration, Fence & Audit State (8)
    sink_active,            \* Set of active downstream executions [node, msg, gen, epoch]
    sink_gen,               \* sink_gen \in 0..1 (monotone generation fence at Sink)
    sink_fenced,            \* sink_fenced \in Nodes \cup {0} (node fenced on gen advance)
    sink_state,             \* sink_state[m] \in {"Pending", "Executed", "Cancelled"}
    sink_prev_state,        \* sink_prev_state[m] (tracks monotone terminal absorption)
    sink_effect_count,      \* sink_effect_count[m] \in Nat (actual downstream side-effects)
    sink_seq,               \* sink_seq[e] \in 0..2 (settled entity sequence at Sink)
    raw_dispatch_count,     \* raw_dispatch_count[m] \in Nat (raw StartExec count before dedup)

    \* 5. Wire Channel, Bucket Clock & Fault Budgets (8)
    InFlight,               \* Bounded wire set of in-flight packets (<= MaxInFlight)
    mature_bucket,          \* mature_bucket \in 0..MaxBucket (sealed & matured bucket frontier)
    cancel_issued,          \* cancel_issued[m] \in BOOLEAN
    cancelled_pre_mature,   \* Audit history ONLY (never read by protocol guards)
    drops,                  \* Packet drops used (0..MaxDrops)
    dups,                   \* Packet duplicates used (0..MaxDups)
    crashes,                \* Node crashes used (0..MaxCrashes)
    reboots                 \* Node reboots used (0..MaxReboots)

chunk_vars  == <<durable_chunks, tombstones, settled_msgs, owns, handoff_ver, pending_handoff, gc_watermark, known_seq>>
permit_vars == <<node_gen, local_permit, node_inflight, permit_sent_seq, permit_recv_seq, pending_permit, last_permit_turn, exec_since_grant>>
gossip_vars == <<alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, need_sync, settle_sync, tomb_sync, probe_sent, peer_fenced, fence_sync, observer_mode>>
sink_vars   == <<sink_active, sink_gen, sink_fenced, sink_state, sink_prev_state, sink_effect_count, sink_seq, raw_dispatch_count>>
env_vars    == <<InFlight, mature_bucket, cancel_issued, cancelled_pre_mature, drops, dups, crashes, reboots>>

vars == <<
    exec_since_grant, observer_mode,
    durable_chunks, tombstones, settled_msgs, owns, handoff_ver, pending_handoff, gc_watermark, known_seq,
    node_gen, local_permit, node_inflight, permit_sent_seq, permit_recv_seq, pending_permit, last_permit_turn,
    alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, need_sync, settle_sync, tomb_sync,
    probe_sent, peer_fenced, fence_sync,
    sink_active, sink_gen, sink_fenced, sink_state, sink_prev_state, sink_effect_count, sink_seq, raw_dispatch_count,
    InFlight, mature_bucket, cancel_issued, cancelled_pre_mature, drops, dups, crashes, reboots
>>

-----------------------------------------------------------------------------
(* Purely Local Node Predicates (Zero Cross-Node State Peeking)            *)

IsExecutingAtNode(i, m) ==
    \E req \in sink_active : req.node = i /\ req.msg = m /\ req.epoch = node_epoch[i]

\* Active unsettled, uncancelled chunks currently owned by node i in due buckets
ActiveOwnedMsgs(i) ==
    {m \in durable_chunks[i] :
        /\ owns[i][m]
        /\ m \notin settled_msgs[i]
        /\ m \notin tombstones[i]
        /\ MsgBucket(m) <= mature_bucket}

ActiveOwnedCount(i) == Cardinality(ActiveOwnedMsgs(i))

CausalReadyLocal(i, m) ==
    IF EnableCausalBarrier
    THEN known_seq[i][MsgEntity(m)] >= MsgSeq(m) - 1
    ELSE TRUE

CancelCausalReadyLocal(i, m) ==
    IF EnableCausalBarrier /\ EnableCancelBarrier
    THEN known_seq[i][MsgEntity(m)] >= MsgSeq(m) - 1
    ELSE TRUE

\* Messages owned by node i that are ready to execute right now
ReadyToExecMsgs(i) ==
    {m \in ActiveOwnedMsgs(i) :
        /\ CausalReadyLocal(i, m)
        /\ ~IsExecutingAtNode(i, m)}

ReadyWorkCount(i) == Cardinality(ReadyToExecMsgs(i))
HasLocalReadyWork(i) == ReadyToExecMsgs(i) /= {}

\* Purely local demand-round stamp at node i (derived from local epoch + permit counters):
\* Strictly increases across every permit transfer, permit receipt, or reboot within a generation;
\* paired with receiver-side watermark rx_permit_turn[dst][src] across NEED_PERMIT, PROBE, and PERMIT_ACK
\* so stale/duplicate demand packets never re-arm obs_ready for an already-observed demand turn.
LocalPermitTurn(i) ==
    node_epoch[i]
    + permit_sent_seq[i][1] + permit_sent_seq[i][2] + permit_sent_seq[i][3]
    + permit_recv_seq[i][1] + permit_recv_seq[i][2] + permit_recv_seq[i][3]

\* Bucket b is locally settled at node i once b is due/sealed, b - 1 is already GC'd,
\* no pending handoff or active execution in b remains at i, and every durable chunk
\* of bucket b on node i is settled and no longer actively owned.
LocalBucketSettled(i, b) ==
    /\ b <= mature_bucket
    /\ gc_watermark[i] = b - 1
    /\ ~(pending_handoff[i].active /\ MsgBucket(pending_handoff[i].msg) = b)
    /\ ~\E m \in durable_chunks[i] :
        /\ MsgBucket(m) = b
        /\ (m \notin settled_msgs[i] \/ owns[i][m] \/ IsExecutingAtNode(i, m))

\* Node i has local unfinished dependency on peer d (purely local check at i!)
NeedsPeerProgress(i, d) ==
    \/ \E m \in durable_chunks[i] :
        /\ m \notin settled_msgs[i]
        /\ ~owns[i][m]
        /\ d \in MsgReplicas(m)
    \/ \E m \in durable_chunks[i] :
        /\ owns[i][m]
        /\ m \notin settled_msgs[i]
        /\ MsgBucket(m) <= mature_bucket
        /\ (   (m \notin tombstones[i] /\ ~CausalReadyLocal(i, m))
            \/ (m \in tombstones[i] /\ ~CancelCausalReadyLocal(i, m)))
        /\ \E mp \in Msgs :
            /\ MsgEntity(mp) = MsgEntity(m)
            /\ MsgSeq(mp) < MsgSeq(m)
            /\ known_seq[i][MsgEntity(m)] < MsgSeq(mp)
            /\ d \in MsgReplicas(mp)
    \/ (EnablePermitConservation /\ HasLocalReadyWork(i) /\ local_permit[i] = 0)
    \/ (pending_handoff[i].active /\ pending_handoff[i].dst = d)
    \/ (pending_permit[i].active /\ pending_permit[i].dst = d)
    \/ \E m \in settled_msgs[i] :
        /\ gc_watermark[i] < MsgBucket(m)
        /\ d \in SettleTargets(i, m)
        /\ settle_sync[i][d][m] /= 2
    \/ \E m \in tombstones[i] :
        /\ gc_watermark[i] < MsgBucket(m)
        /\ d \in MsgReplicas(m) \ {i}
        /\ tomb_sync[i][d][m] /= 2

InitialOwnedCount(j) ==
    Cardinality({m \in Msgs : MsgInitOwner(m) = j /\ MsgBucket(m) = 0})

MakeRejoinSync(sender, target) ==
    [type    |-> "REJOIN_SYNC",
     src     |-> sender,
     dst     |-> target,
     gen     |-> node_gen[sender],
     wm      |-> gc_watermark[sender],
     settled |-> settled_msgs[sender],
     kseq    |-> known_seq[sender]]

-----------------------------------------------------------------------------
(* Initial State                                                           *)

Init ==
    /\ exec_since_grant     = [i \in Nodes |-> 0]
    /\ observer_mode        = [i \in Nodes |-> FALSE]
    /\ durable_chunks       = [i \in Nodes |-> {m \in Msgs : i \in MsgReplicas(m)}]
    /\ tombstones           = [i \in Nodes |-> {}]
    /\ settled_msgs         = [i \in Nodes |-> {}]
    /\ owns                 = [i \in Nodes |-> [m \in Msgs |-> (i = MsgInitOwner(m))]]
    /\ handoff_ver          = [i \in Nodes |-> [m \in Msgs |-> 0]]
    /\ pending_handoff      = [i \in Nodes |-> NoHandoff]
    /\ gc_watermark         = [i \in Nodes |-> -1]
    /\ known_seq            = [i \in Nodes |-> [e \in Entities |-> 0]]
    /\ node_gen             = [i \in Nodes |-> 0]
    /\ local_permit         = [i \in Nodes |-> IF i = InitPermitNode THEN CMax ELSE 0]
    /\ node_inflight        = [i \in Nodes |-> 0]
    /\ permit_sent_seq      = [i \in Nodes |-> [j \in Nodes |-> 0]]
    /\ permit_recv_seq      = [i \in Nodes |-> [j \in Nodes |-> 0]]
    /\ pending_permit       = [i \in Nodes |-> NoPermitXfer]
    /\ last_permit_turn     = [i \in Nodes |-> [j \in Nodes |-> -1]]
    /\ alive                = [i \in Nodes |-> TRUE]
    /\ healing              = [i \in Nodes |-> FALSE]
    /\ fenced_self          = [i \in Nodes |-> FALSE]
    /\ node_epoch           = [i \in Nodes |-> 0]
    /\ obs_owned            = [i \in Nodes |-> [j \in Nodes |-> InitialOwnedCount(j)]]
    /\ obs_ready            = [i \in Nodes |-> [j \in Nodes |-> FALSE]]
    /\ rx_permit_turn       = [i \in Nodes |-> [j \in Nodes |-> -1]]
    /\ need_sync            = [i \in Nodes |-> [j \in Nodes |-> 0]]
    /\ settle_sync          = [i \in Nodes |-> [j \in Nodes |-> [m \in Msgs |-> 2]]]
    /\ tomb_sync            = [i \in Nodes |-> [j \in Nodes |-> [m \in Msgs |-> 2]]]
    /\ probe_sent           = [i \in Nodes |-> [j \in Nodes |-> FALSE]]
    /\ peer_fenced          = [i \in Nodes |-> [j \in Nodes |-> FALSE]]
    /\ fence_sync           = [i \in Nodes |-> [j \in Nodes |-> 2]]
    /\ sink_active          = {}
    /\ sink_gen             = 0
    /\ sink_fenced          = 0
    /\ sink_state           = [m \in Msgs |-> "Pending"]
    /\ sink_prev_state      = [m \in Msgs |-> "Pending"]
    /\ sink_effect_count    = [m \in Msgs |-> 0]
    /\ sink_seq             = [e \in Entities |-> 0]
    /\ raw_dispatch_count   = [m \in Msgs |-> 0]
    /\ InFlight             = {}
    /\ mature_bucket        = 0
    /\ cancel_issued        = [m \in Msgs |-> FALSE]
    /\ cancelled_pre_mature = [m \in Msgs |-> FALSE]
    /\ drops                = 0
    /\ dups                 = 0
    /\ crashes              = 0
    /\ reboots              = 0

-----------------------------------------------------------------------------
(* 1. Field A: Mass-1 Chunk Ownership Handoff (Demand-Hysteresis >= 2)     *)

\* Node i hands off active chunk m to replica j when discrete hysteresis
\* ActiveOwnedCount(i) >= obs_owned[i][j] + 2 holds (eliminating ping-pong).
InitiateHandoff(i, j, m) ==
    /\ ~observer_mode[i]
    /\ alive[i]
    /\ ~healing[i]
    /\ ~fenced_self[i]
    /\ i /= j
    /\ ~peer_fenced[i][j]
    /\ fence_sync[i][j] = 2
    /\ ~pending_handoff[i].active
    /\ m \in ActiveOwnedMsgs(i)
    /\ ~IsExecutingAtNode(i, m)
    /\ j \in MsgReplicas(m)
    /\ handoff_ver[i][m] = 0
    /\ ActiveOwnedCount(i) >= obs_owned[i][j] + 2
    /\ Cardinality(InFlight) < MaxInFlight
    /\ LET pkt == [type |-> "HANDOFF", src |-> i, dst |-> j, msg |-> m, ver |-> 1] IN
       /\ owns'            = [owns EXCEPT ![i][m] = FALSE]
       /\ handoff_ver'     = [handoff_ver EXCEPT ![i][m] = 1]
       /\ pending_handoff' = [pending_handoff EXCEPT ![i] = [active |-> TRUE, dst |-> j, msg |-> m, ver |-> 1]]
       /\ obs_owned'       = [obs_owned EXCEPT ![i][j] = @ + 1]
       /\ InFlight'        = InFlight \cup {pkt}
    /\ UNCHANGED <<
        durable_chunks, tombstones, settled_msgs, gc_watermark, known_seq,
        permit_vars,
        observer_mode, alive, healing, fenced_self, node_epoch, obs_ready, rx_permit_turn, need_sync, settle_sync, tomb_sync,
        probe_sent, peer_fenced, fence_sync,
        sink_vars,
        mature_bucket, cancel_issued, cancelled_pre_mature, drops, dups, crashes, reboots
       >>

\* Purely local suspicion arming upon unacknowledged retransmission to a crash-eligible peer.
ArmSuspect(i, j, is_retransmit) ==
    IF is_retransmit /\ EnableFaults /\ EnableTakeover /\ j \in CrashableNodes \ {i}
       /\ node_gen[i] = 0 /\ ~peer_fenced[i][j]
    THEN [probe_sent EXCEPT ![i][j] = TRUE]
    ELSE probe_sent

RetransmitHandoff(i, j) ==
    /\ EnableFaults
    /\ alive[i]
    /\ ~healing[i]
    /\ ~fenced_self[i]
    /\ pending_handoff[i].active
    /\ pending_handoff[i].dst = j
    /\ ~peer_fenced[i][j]
    /\ fence_sync[i][j] = 2
    /\ Cardinality(InFlight) + 1 < MaxInFlight
    /\ probe_sent' = ArmSuspect(i, j, TRUE)
    /\ LET h   == pending_handoff[i]
           pkt == [type |-> "HANDOFF", src |-> i, dst |-> h.dst, msg |-> h.msg, ver |-> h.ver]
       IN  InFlight' = InFlight \cup {pkt}
    /\ UNCHANGED <<
        chunk_vars, permit_vars,
        observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, need_sync, settle_sync,
        tomb_sync, peer_fenced, fence_sync,
        sink_vars,
        mature_bucket, cancel_issued, cancelled_pre_mature, drops, dups, crashes, reboots
       >>

-----------------------------------------------------------------------------
(* 2. Field B: Generation-Scoped Scalar Permit Demand & Transfer           *)

SendNeedPermit(i, j) ==
    /\ EnablePermitConservation
    /\ alive[i]
    /\ ~healing[i]
    /\ ~fenced_self[i]
    /\ i /= j
    /\ ~peer_fenced[i][j]
    /\ fence_sync[i][j] = 2
    /\ ~(pending_permit[i].active /\ pending_permit[i].dst = j)
    /\ HasLocalReadyWork(i)
    /\ local_permit[i] = 0
    /\ (need_sync[i][j] = 0 \/ (EnableFaults /\ need_sync[i][j] = 1))
    /\ Cardinality(InFlight) + 1 < MaxInFlight
    /\ probe_sent' = ArmSuspect(i, j, need_sync[i][j] = 1)
    /\ need_sync'  = [need_sync EXCEPT ![i][j] = 1]
    /\ InFlight'   = InFlight \cup
         {[type |-> "NEED_PERMIT", src |-> i, dst |-> j, gen |-> node_gen[i],
           turn |-> LocalPermitTurn(i), sent |-> permit_sent_seq[i][j]]}
    /\ UNCHANGED <<
        chunk_vars, permit_vars,
        observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, settle_sync, tomb_sync,
        peer_fenced, fence_sync,
        sink_vars,
        mature_bucket, cancel_issued, cancelled_pre_mature, drops, dups, crashes, reboots
       >>

\* Yield an idle slot on surplus, or after completing a quantum under contention.
InitiatePermitTransfer(i, j) ==
    /\ EnablePermitConservation
    /\ ~observer_mode[i]
    /\ alive[i]
    /\ ~healing[i]
    /\ ~fenced_self[i]
    /\ i /= j
    /\ ~peer_fenced[i][j]
    /\ fence_sync[i][j] = 2
    /\ ~pending_permit[i].active
    /\ local_permit[i] > node_inflight[i]
    /\ IF EnablePermitHysteresis
       THEN \/ local_permit[i] > ReadyWorkCount(i)
            \/ (PermitYieldQuantum > 0 /\ exec_since_grant[i] >= PermitYieldQuantum)
       ELSE TRUE
    /\ obs_ready[i][j]
    /\ permit_sent_seq[i][j] < MaxPermitSeq
    /\ Cardinality(InFlight) < MaxInFlight
    /\ LET next_s == permit_sent_seq[i][j] + 1
           pkt    == [type |-> "PERMIT", src |-> i, dst |-> j, gen |-> node_gen[i], seq |-> next_s]
       IN
       /\ local_permit'     = [local_permit EXCEPT ![i] = @ - 1]
       /\ permit_sent_seq'  = [permit_sent_seq EXCEPT ![i][j] = next_s]
       /\ pending_permit'   = [pending_permit EXCEPT ![i] =
                                [active |-> TRUE, dst |-> j, gen |-> node_gen[i], seq |-> next_s]]
       /\ last_permit_turn' = [last_permit_turn EXCEPT ![i][j] = rx_permit_turn[i][j]]
       /\ obs_ready'        = [obs_ready EXCEPT ![i][j] = FALSE]
       /\ need_sync'        = [need_sync EXCEPT ![i] = [k \in Nodes |-> 0]]
       /\ InFlight'         = InFlight \cup {pkt}
    /\ UNCHANGED <<
        chunk_vars,
        exec_since_grant, node_gen, node_inflight, permit_recv_seq,
        observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, rx_permit_turn, settle_sync, tomb_sync,
        probe_sent, peer_fenced, fence_sync,
        sink_vars,
        mature_bucket, cancel_issued, cancelled_pre_mature, drops, dups, crashes, reboots
       >>

RetransmitPermit(i, j) ==
    /\ EnableFaults
    /\ EnablePermitConservation
    /\ alive[i]
    /\ ~healing[i]
    /\ ~fenced_self[i]
    /\ pending_permit[i].active
    /\ pending_permit[i].dst = j
    /\ pending_permit[i].gen = node_gen[i]
    /\ ~peer_fenced[i][j]
    /\ fence_sync[i][j] = 2
    /\ Cardinality(InFlight) + 1 < MaxInFlight
    /\ probe_sent' = ArmSuspect(i, j, TRUE)
    /\ LET p   == pending_permit[i]
           pkt == [type |-> "PERMIT", src |-> i, dst |-> p.dst, gen |-> p.gen, seq |-> p.seq]
       IN  InFlight' = InFlight \cup {pkt}
    /\ UNCHANGED <<
        chunk_vars, permit_vars,
        observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, need_sync, settle_sync,
        tomb_sync, peer_fenced, fence_sync,
        sink_vars,
        mature_bucket, cancel_issued, cancelled_pre_mature, drops, dups, crashes, reboots
       >>

-----------------------------------------------------------------------------
(* 3. Downstream Execution, Linearizable Sink Fence & Causal Barrier       *)

StartExec(i, m) ==
    /\ ~observer_mode[i]
    /\ alive[i]
    /\ ~healing[i]
    /\ ~fenced_self[i]
    /\ m \in ReadyToExecMsgs(i)
    /\ (IF EnablePermitConservation THEN local_permit[i] > node_inflight[i] ELSE TRUE)
    /\ (IF EnableCausalBarrier THEN sink_seq[MsgEntity(m)] >= MsgSeq(m) - 1 ELSE TRUE)
    /\ IF node_gen[i] < sink_gen \/ sink_fenced = i
       THEN \* Stale-generation or fenced node is rejected at the Sink fence and learns (sink_gen, sink_fenced):
            IF i = sink_fenced
            THEN /\ fenced_self'      = [fenced_self EXCEPT ![i] = TRUE]
                 /\ node_gen'         = [node_gen EXCEPT ![i] = sink_gen]
                 /\ exec_since_grant' = [exec_since_grant EXCEPT ![i] = 0]
                 /\ local_permit'     = [local_permit EXCEPT ![i] = 0]
                 /\ node_inflight'    = [node_inflight EXCEPT ![i] = 0]
                 /\ permit_sent_seq'  = [permit_sent_seq EXCEPT ![i] = [k \in Nodes |-> 0]]
                 /\ permit_recv_seq'  = [permit_recv_seq EXCEPT ![i] = [k \in Nodes |-> 0]]
                 /\ pending_permit'   = [pending_permit EXCEPT ![i] = NoPermitXfer]
                 /\ last_permit_turn' = [last_permit_turn EXCEPT ![i] = [k \in Nodes |-> -1]]
                 /\ pending_handoff'  = [pending_handoff EXCEPT ![i] = NoHandoff]
                 /\ owns'             = [owns EXCEPT ![i] = [x \in Msgs |-> FALSE]]
                 /\ obs_ready'        = [obs_ready EXCEPT ![i] = [k \in Nodes |-> FALSE]]
                 /\ rx_permit_turn'   = [rx_permit_turn EXCEPT ![i] = [k \in Nodes |-> -1]]
                 /\ need_sync'        = [need_sync EXCEPT ![i] = [k \in Nodes |-> 0]]
                 /\ settle_sync'      = [settle_sync EXCEPT ![i] = [k \in Nodes |-> [x \in Msgs |-> 2]]]
                 /\ tomb_sync'        = [tomb_sync EXCEPT ![i] = [k \in Nodes |-> [x \in Msgs |-> 2]]]
                 /\ probe_sent'       = [probe_sent EXCEPT ![i] = [k \in Nodes |-> FALSE]]
                 /\ UNCHANGED <<
                     durable_chunks, tombstones, settled_msgs, handoff_ver, gc_watermark, known_seq,
                     observer_mode, alive, healing, node_epoch, obs_owned,
                     peer_fenced, fence_sync,
                     sink_vars, env_vars
                    >>
            ELSE LET d == sink_fenced IN
                 /\ node_gen'         = [node_gen EXCEPT ![i] = sink_gen]
                 /\ known_seq'        = [known_seq EXCEPT ![i] =
                                          [e \in Entities |-> Max(@[e], sink_seq[e])]]
                 /\ exec_since_grant' = [exec_since_grant EXCEPT ![i] = 0]
                 /\ local_permit'     = [local_permit EXCEPT ![i] = 0]
                 /\ node_inflight'    = [node_inflight EXCEPT ![i] = 0]
                 /\ permit_sent_seq'  = [permit_sent_seq EXCEPT ![i] = [k \in Nodes |-> 0]]
                 /\ permit_recv_seq'  = [permit_recv_seq EXCEPT ![i] = [k \in Nodes |-> 0]]
                 /\ pending_permit'   = [pending_permit EXCEPT ![i] = NoPermitXfer]
                 /\ last_permit_turn' = [last_permit_turn EXCEPT ![i] = [k \in Nodes |-> -1]]
                 /\ pending_handoff'  = [pending_handoff EXCEPT ![i] =
                                          IF @.active /\ (@.dst = d \/ @.msg \in settled_msgs[i] \/ MsgBucket(@.msg) <= gc_watermark[i])
                                          THEN NoHandoff ELSE @]
                 /\ owns'             = [owns EXCEPT ![i] =
                                          [x \in Msgs |->
                                              IF MsgBucket(x) <= gc_watermark[i] \/ x \in settled_msgs[i]
                                              THEN FALSE
                                              ELSE IF x \in durable_chunks[i]
                                                      /\ MsgReplicas(x) = {d, i}
                                              THEN TRUE
                                              ELSE IF pending_handoff[i].active /\ pending_handoff[i].dst = d
                                                      /\ pending_handoff[i].msg = x
                                              THEN TRUE
                                              ELSE @[x]]]
                 /\ peer_fenced'      = [peer_fenced EXCEPT ![i][d] = TRUE]
                 /\ probe_sent'       = [probe_sent EXCEPT ![i][d] = FALSE]
                 /\ obs_ready'        = [obs_ready EXCEPT ![i] = [k \in Nodes |-> FALSE]]
                 /\ rx_permit_turn'   = [rx_permit_turn EXCEPT ![i] = [k \in Nodes |-> -1]]
                 /\ need_sync'        = [need_sync EXCEPT ![i] = [k \in Nodes |-> 0]]
                 /\ settle_sync'      = [settle_sync EXCEPT ![i] =
                                          [k \in Nodes |-> [x \in Msgs |->
                                              IF x \in settled_msgs[i] /\ d \in MsgReplicas(x)
                                                 /\ k \in SettleTargets(i, x) \ {d}
                                              THEN IF @[k][x] = 2 THEN 0 ELSE @[k][x]
                                              ELSE @[k][x]]]]
                 /\ UNCHANGED <<
                     durable_chunks, tombstones, settled_msgs, handoff_ver, gc_watermark,
                     observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, tomb_sync,
                     fence_sync,
                     sink_vars, env_vars
                    >>
       ELSE IF ~EnableStartExecGuard \/ sink_state[m] = "Pending"
            THEN \* Linearizable Sink admits m into sink_active only while Pending with no active duplicate:
                 /\ (EnableStartExecGuard => ~\E req \in sink_active : req.msg = m)
                 /\ sink_active'        = sink_active \cup
                                            {[node |-> i, msg |-> m, gen |-> node_gen[i], epoch |-> node_epoch[i]]}
                 /\ node_inflight'      = [node_inflight EXCEPT ![i] =
                                            IF EnablePermitConservation THEN @ + 1 ELSE @]
                 /\ raw_dispatch_count' = [raw_dispatch_count EXCEPT ![m] = @ + 1]
                 /\ UNCHANGED <<
                     chunk_vars,
                     exec_since_grant, node_gen, local_permit, permit_sent_seq, permit_recv_seq, pending_permit, last_permit_turn,
                     gossip_vars,
                     sink_gen, sink_fenced, sink_state, sink_prev_state, sink_effect_count, sink_seq,
                     env_vars
                    >>
            ELSE \* Already-settled terminal state at Sink ("Executed" or "Cancelled") is an absorbing
                 \* fixed point: Sink refuses admission into sink_active and returns settled cursor.
                 LET e == MsgEntity(m) IN
                 /\ raw_dispatch_count' = [raw_dispatch_count EXCEPT ![m] = @ + 1]
                 /\ IF gc_watermark[i] < MsgBucket(m)
                    THEN /\ settled_msgs' = [settled_msgs EXCEPT ![i] = @ \cup {m}]
                         /\ owns'         = [owns EXCEPT ![i][m] = FALSE]
                         /\ settle_sync'  = [settle_sync EXCEPT ![i] =
                                              [j \in Nodes |-> [x \in Msgs |->
                                                  IF x = m /\ j \in SettleTargets(i, m) /\ @[j][x] = 2
                                                  THEN 0 ELSE @[j][x]]]]
                    ELSE UNCHANGED <<settled_msgs, owns, settle_sync>>
                 /\ known_seq'          = [known_seq EXCEPT ![i][e] = Max(@, sink_seq[e])]
                 /\ UNCHANGED <<
                     durable_chunks, tombstones, handoff_ver, pending_handoff, gc_watermark,
                     permit_vars,
                     observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn,
                     need_sync, tomb_sync, probe_sent, peer_fenced, fence_sync,
                     sink_active, sink_gen, sink_fenced, sink_state, sink_prev_state, sink_effect_count, sink_seq,
                     env_vars
                    >>

\* Linearizable Sink completes an active downstream execution under generation fence:
\*   Pending -> Executed (1 side-effect); Executed or Cancelled -> absorbing idempotent no-op.
FinishExec(req) ==
    /\ req \in sink_active
    /\ req.gen = sink_gen
    /\ req.node /= sink_fenced
    /\ LET i         == req.node
           m         == req.msg
           e         == MsgEntity(m)
           was_pend  == (sink_state[m] = "Pending")
           new_state == IF was_pend THEN "Executed" ELSE sink_state[m]
           new_seq   == Max(sink_seq[e], MsgSeq(m))
           same_ep   == (alive[i] /\ ~healing[i] /\ ~fenced_self[i] /\ node_epoch[i] = req.epoch /\ node_gen[i] = req.gen)
       IN
       /\ sink_active'       = sink_active \ {req}
       /\ sink_prev_state'   = [sink_prev_state EXCEPT ![m] = sink_state[m]]
       /\ sink_state'        = [sink_state EXCEPT ![m] = new_state]
       /\ sink_effect_count' = [sink_effect_count EXCEPT ![m] = IF was_pend THEN @ + 1 ELSE @]
       /\ sink_seq'          = [sink_seq EXCEPT ![e] = new_seq]
       /\ exec_since_grant' = [exec_since_grant EXCEPT ![i] = IF same_ep /\ @ < PermitYieldQuantum THEN @ + 1 ELSE @]
       /\ IF same_ep
          THEN /\ node_inflight' = [node_inflight EXCEPT ![i] =
                                     IF EnablePermitConservation /\ @ > 0 THEN @ - 1 ELSE @]
               /\ IF gc_watermark[i] < MsgBucket(m)
                  THEN /\ settled_msgs' = [settled_msgs EXCEPT ![i] = @ \cup {m}]
                       /\ owns'         = [owns EXCEPT ![i][m] = FALSE]
                       /\ settle_sync'  = [settle_sync EXCEPT ![i] =
                                            [j \in Nodes |-> [x \in Msgs |->
                                                IF x = m /\ j \in SettleTargets(i, m) /\ @[j][x] = 2
                                                THEN 0 ELSE @[j][x]]]]
                  ELSE UNCHANGED <<settled_msgs, owns, settle_sync>>
               /\ known_seq'     = [known_seq EXCEPT ![i][e] = Max(@, new_seq)]
          ELSE UNCHANGED <<node_inflight, settled_msgs, owns, settle_sync, known_seq>>
    /\ UNCHANGED <<
        durable_chunks, tombstones, handoff_ver, pending_handoff, gc_watermark,
        node_gen, local_permit, permit_sent_seq, permit_recv_seq, pending_permit, last_permit_turn,
        observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, need_sync, tomb_sync,
        probe_sent, peer_fenced, fence_sync,
        sink_gen, sink_fenced, raw_dispatch_count,
        env_vars
       >>

\* Orphaned RPC connection from a crashed/rebooted node process may abort before committing at Sink.
AbortOrphanedExec(req) ==
    /\ EnableFaults
    /\ req \in sink_active
    /\ (~alive[req.node] \/ node_epoch[req.node] > req.epoch)
    /\ sink_active' = sink_active \ {req}
    /\ UNCHANGED <<
        chunk_vars, permit_vars, gossip_vars,
        sink_gen, sink_fenced, sink_state, sink_prev_state, sink_effect_count, sink_seq, raw_dispatch_count,
        env_vars
       >>

-----------------------------------------------------------------------------
(* 4. Axiom 4: Delayed Bucket Maturity, Cancel Tombstone & Whole-Bucket GC *)

\* Client records monotone cancel intent (tombstone) on replica r \in MsgReplicas(m).
\* Terminal transition of sink_state[m] := "Cancelled" at the linearizable Sink is ONLY
\* permitted when bucket is due, generation fence holds (node_gen[r] = sink_gen /\ sink_fenced /= r),
\* m is NOT in sink_active, and the predecessor causal barrier holds.
IssueCancel(m, r) ==
    /\ m \in CancellableMsgs
    /\ r \in MsgReplicas(m)
    /\ ~observer_mode[r]
    /\ alive[r]
    /\ ~healing[r]
    /\ ~fenced_self[r]
    /\ ~cancel_issued[m]
    /\ cancel_issued' = [cancel_issued EXCEPT ![m] = TRUE]
    /\ IF gc_watermark[r] < MsgBucket(m)
       THEN /\ tombstones' = [tombstones EXCEPT ![r] = @ \cup {m}]
            /\ tomb_sync'  = [tomb_sync EXCEPT ![r] =
                               [j \in Nodes |-> [x \in Msgs |->
                                   IF x = m /\ j \in MsgReplicas(m) \ {r} /\ @[j][x] = 2
                                   THEN 0 ELSE @[j][x]]]]
       ELSE UNCHANGED <<tombstones, tomb_sync>>
    /\ LET all_rep_tomb == \A k \in MsgReplicas(m) :
                              (k = r \/ m \in tombstones[k])
       IN  cancelled_pre_mature' = [cancelled_pre_mature EXCEPT ![m] =
                                     (@ \/ (mature_bucket < MsgBucket(m) /\ all_rep_tomb))]
    /\ IF /\ mature_bucket >= MsgBucket(m)
          /\ sink_state[m] = "Pending"
          /\ ~\E req \in sink_active : req.msg = m
          /\ node_gen[r] = sink_gen
          /\ sink_fenced /= r
          /\ CancelCausalReadyLocal(r, m)
          /\ (IF EnableCausalBarrier /\ EnableCancelBarrier
              THEN sink_seq[MsgEntity(m)] >= MsgSeq(m) - 1
              ELSE TRUE)
       THEN \* Generation-fenced, causally gated conditional transition at linearizable Sink
            LET e       == MsgEntity(m)
                new_seq == Max(sink_seq[e], MsgSeq(m))
            IN
            /\ sink_prev_state' = [sink_prev_state EXCEPT ![m] = sink_state[m]]
            /\ sink_state'      = [sink_state EXCEPT ![m] = "Cancelled"]
            /\ sink_seq'        = [sink_seq EXCEPT ![e] = new_seq]
            /\ known_seq'       = [known_seq EXCEPT ![r][e] = Max(@, new_seq)]
       ELSE UNCHANGED <<sink_prev_state, sink_state, sink_seq, known_seq>>
    /\ UNCHANGED <<
        durable_chunks, settled_msgs, owns, handoff_ver, pending_handoff, gc_watermark,
        permit_vars,
        observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, need_sync, settle_sync,
        probe_sent, peer_fenced, fence_sync,
        sink_active, sink_gen, sink_fenced, sink_effect_count, raw_dispatch_count,
        InFlight, mature_bucket, drops, dups, crashes, reboots
       >>

\* Replica i propagates monotone cancel tombstone m to sibling replica j.
SendTombstone(i, j, m) ==
    /\ alive[i]
    /\ ~healing[i]
    /\ ~fenced_self[i]
    /\ m \in tombstones[i]
    /\ j \in MsgReplicas(m) \ {i}
    /\ ~peer_fenced[i][j]
    /\ fence_sync[i][j] = 2
    /\ (tomb_sync[i][j][m] = 0 \/ (EnableFaults /\ tomb_sync[i][j][m] = 1))
    /\ gc_watermark[i] < MsgBucket(m)
    /\ Cardinality(InFlight) + 1 < MaxInFlight
    /\ probe_sent' = ArmSuspect(i, j, tomb_sync[i][j][m] = 1)
    /\ tomb_sync'  = [tomb_sync EXCEPT ![i][j][m] = 1]
    /\ InFlight'   = InFlight \cup {[type |-> "TOMB", src |-> i, dst |-> j, msg |-> m]}
    /\ UNCHANGED <<
        chunk_vars, permit_vars,
        observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, need_sync, settle_sync,
        peer_fenced, fence_sync,
        sink_vars,
        mature_bucket, cancel_issued, cancelled_pre_mature, drops, dups, crashes, reboots
       >>

\* Time bucket clock advances mature_bucket -> mature_bucket + 1 (sealing & maturing delayed bucket).
AdvanceBucketClock ==
    /\ mature_bucket < MaxBucket
    /\ mature_bucket' = mature_bucket + 1
    /\ UNCHANGED <<chunk_vars, permit_vars, gossip_vars, sink_vars,
                   InFlight, cancel_issued, cancelled_pre_mature, drops, dups, crashes, reboots>>

\* Active owner i settles tombstoned message m without downstream execution dispatch.
\* Enforces predecessor causal barrier, no in-flight execution at Sink, and Sink generation fence!
SuppressCancelled(i, m) ==
    /\ ~observer_mode[i]
    /\ alive[i]
    /\ ~healing[i]
    /\ ~fenced_self[i]
    /\ owns[i][m]
    /\ m \in durable_chunks[i]
    /\ m \in tombstones[i]
    /\ m \notin settled_msgs[i]
    /\ ~\E req \in sink_active : req.msg = m
    /\ MsgBucket(m) <= mature_bucket
    /\ CancelCausalReadyLocal(i, m)
    /\ (IF EnableCausalBarrier /\ EnableCancelBarrier
        THEN sink_seq[MsgEntity(m)] >= MsgSeq(m) - 1
        ELSE TRUE)
    /\ IF node_gen[i] < sink_gen \/ sink_fenced = i
       THEN \* Stale-generation or fenced zombie node is rejected by Sink fence (sink_vars UNCHANGED):
            IF i = sink_fenced
            THEN /\ fenced_self'      = [fenced_self EXCEPT ![i] = TRUE]
                 /\ node_gen'         = [node_gen EXCEPT ![i] = sink_gen]
                 /\ exec_since_grant' = [exec_since_grant EXCEPT ![i] = 0]
                 /\ local_permit'     = [local_permit EXCEPT ![i] = 0]
                 /\ node_inflight'    = [node_inflight EXCEPT ![i] = 0]
                 /\ permit_sent_seq'  = [permit_sent_seq EXCEPT ![i] = [k \in Nodes |-> 0]]
                 /\ permit_recv_seq'  = [permit_recv_seq EXCEPT ![i] = [k \in Nodes |-> 0]]
                 /\ pending_permit'   = [pending_permit EXCEPT ![i] = NoPermitXfer]
                 /\ last_permit_turn' = [last_permit_turn EXCEPT ![i] = [k \in Nodes |-> -1]]
                 /\ pending_handoff'  = [pending_handoff EXCEPT ![i] = NoHandoff]
                 /\ owns'             = [owns EXCEPT ![i] = [x \in Msgs |-> FALSE]]
                 /\ obs_ready'        = [obs_ready EXCEPT ![i] = [k \in Nodes |-> FALSE]]
                 /\ rx_permit_turn'   = [rx_permit_turn EXCEPT ![i] = [k \in Nodes |-> -1]]
                 /\ need_sync'        = [need_sync EXCEPT ![i] = [k \in Nodes |-> 0]]
                 /\ settle_sync'      = [settle_sync EXCEPT ![i] = [k \in Nodes |-> [x \in Msgs |-> 2]]]
                 /\ tomb_sync'        = [tomb_sync EXCEPT ![i] = [k \in Nodes |-> [x \in Msgs |-> 2]]]
                 /\ probe_sent'       = [probe_sent EXCEPT ![i] = [k \in Nodes |-> FALSE]]
                 /\ UNCHANGED <<
                     durable_chunks, tombstones, settled_msgs, handoff_ver, gc_watermark, known_seq,
                     observer_mode, alive, healing, node_epoch, obs_owned,
                     peer_fenced, fence_sync,
                     sink_vars, env_vars
                    >>
            ELSE LET d == sink_fenced IN
                 /\ node_gen'         = [node_gen EXCEPT ![i] = sink_gen]
                 /\ known_seq'        = [known_seq EXCEPT ![i] =
                                          [e \in Entities |-> Max(@[e], sink_seq[e])]]
                 /\ exec_since_grant' = [exec_since_grant EXCEPT ![i] = 0]
                 /\ local_permit'     = [local_permit EXCEPT ![i] = 0]
                 /\ node_inflight'    = [node_inflight EXCEPT ![i] = 0]
                 /\ permit_sent_seq'  = [permit_sent_seq EXCEPT ![i] = [k \in Nodes |-> 0]]
                 /\ permit_recv_seq'  = [permit_recv_seq EXCEPT ![i] = [k \in Nodes |-> 0]]
                 /\ pending_permit'   = [pending_permit EXCEPT ![i] = NoPermitXfer]
                 /\ last_permit_turn' = [last_permit_turn EXCEPT ![i] = [k \in Nodes |-> -1]]
                 /\ pending_handoff'  = [pending_handoff EXCEPT ![i] =
                                          IF @.active /\ (@.dst = d \/ @.msg \in settled_msgs[i] \/ MsgBucket(@.msg) <= gc_watermark[i])
                                          THEN NoHandoff ELSE @]
                 /\ owns'             = [owns EXCEPT ![i] =
                                          [x \in Msgs |->
                                              IF MsgBucket(x) <= gc_watermark[i] \/ x \in settled_msgs[i]
                                              THEN FALSE
                                              ELSE IF x \in durable_chunks[i]
                                                      /\ MsgReplicas(x) = {d, i}
                                              THEN TRUE
                                              ELSE IF pending_handoff[i].active /\ pending_handoff[i].dst = d
                                                      /\ pending_handoff[i].msg = x
                                              THEN TRUE
                                              ELSE @[x]]]
                 /\ peer_fenced'      = [peer_fenced EXCEPT ![i][d] = TRUE]
                 /\ probe_sent'       = [probe_sent EXCEPT ![i][d] = FALSE]
                 /\ obs_ready'        = [obs_ready EXCEPT ![i] = [k \in Nodes |-> FALSE]]
                 /\ rx_permit_turn'   = [rx_permit_turn EXCEPT ![i] = [k \in Nodes |-> -1]]
                 /\ need_sync'        = [need_sync EXCEPT ![i] = [k \in Nodes |-> 0]]
                 /\ settle_sync'      = [settle_sync EXCEPT ![i] =
                                          [k \in Nodes |-> [x \in Msgs |->
                                              IF x \in settled_msgs[i] /\ d \in MsgReplicas(x)
                                                 /\ k \in SettleTargets(i, x) \ {d}
                                              THEN IF @[k][x] = 2 THEN 0 ELSE @[k][x]
                                              ELSE @[k][x]]]]
                 /\ UNCHANGED <<
                     durable_chunks, tombstones, settled_msgs, handoff_ver, gc_watermark,
                     observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, tomb_sync,
                     fence_sync,
                     sink_vars, env_vars
                    >>
       ELSE LET e         == MsgEntity(m)
                was_pend  == (sink_state[m] = "Pending")
                new_state == IF was_pend THEN "Cancelled" ELSE sink_state[m]
                new_seq   == Max(sink_seq[e], MsgSeq(m))
            IN
            /\ settled_msgs'    = [settled_msgs EXCEPT ![i] = @ \cup {m}]
            /\ owns'            = [owns EXCEPT ![i][m] = FALSE]
            /\ settle_sync'     = [settle_sync EXCEPT ![i] =
                                    [j \in Nodes |-> [x \in Msgs |->
                                        IF x = m /\ j \in SettleTargets(i, m) /\ @[j][x] = 2
                                        THEN 0 ELSE @[j][x]]]]
            /\ known_seq'       = [known_seq EXCEPT ![i][e] = Max(@, new_seq)]
            /\ sink_prev_state' = [sink_prev_state EXCEPT ![m] = sink_state[m]]
            /\ sink_state'      = [sink_state EXCEPT ![m] = new_state]
            /\ sink_seq'        = [sink_seq EXCEPT ![e] = new_seq]
            /\ UNCHANGED <<
                durable_chunks, tombstones, handoff_ver, pending_handoff, gc_watermark,
                permit_vars,
                observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, need_sync, tomb_sync,
                probe_sent, peer_fenced, fence_sync,
                sink_active, sink_gen, sink_fenced, sink_effect_count, raw_dispatch_count,
                env_vars
               >>

\* Node i propagates settlement notice of m to replica/causal targets.
SendSettle(i, j, m) ==
    /\ alive[i]
    /\ ~healing[i]
    /\ ~fenced_self[i]
    /\ m \in settled_msgs[i]
    /\ j \in SettleTargets(i, m)
    /\ ~peer_fenced[i][j]
    /\ fence_sync[i][j] = 2
    /\ (settle_sync[i][j][m] = 0 \/ (EnableFaults /\ settle_sync[i][j][m] = 1))
    /\ gc_watermark[i] < MsgBucket(m)
    /\ Cardinality(InFlight) + 1 < MaxInFlight
    /\ probe_sent'  = ArmSuspect(i, j, settle_sync[i][j][m] = 1)
    /\ settle_sync' = [settle_sync EXCEPT ![i][j][m] = 1]
    /\ InFlight'    = InFlight \cup {[type |-> "SETTLE", src |-> i, dst |-> j, msg |-> m]}
    /\ UNCHANGED <<
        chunk_vars, permit_vars,
        observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, need_sync, tomb_sync,
        peer_fenced, fence_sync,
        sink_vars,
        mature_bucket, cancel_issued, cancelled_pre_mature, drops, dups, crashes, reboots
       >>

\* Whole-Bucket Payload & Tombstone GC:
\* Once bucket b is sealed/matured, locally settled (every local durable chunk of bucket b is
\* confirmed in settled_msgs[i]), and all live-replica settlement/tombstone barriers initiated by
\* node i for bucket b are acknowledged, node i advances monotone gc_watermark[i] := b and
\* physically unlinks all bucket-b chunks, tombstones, and per-message sync slots (retaining
\* cross-bucket entity causal cursors known_seq[i][e]).
WholeBucketGC(i, b) ==
    /\ ~observer_mode[i]
    /\ alive[i]
    /\ ~healing[i]
    /\ (fenced_self[i] => ~\E req \in sink_active : req.node = i)
    /\ LocalBucketSettled(i, b)
    /\ \A m \in settled_msgs[i] :
        (MsgBucket(m) = b) =>
            \A j \in SettleTargets(i, m) : fenced_self[i] \/ peer_fenced[i][j] \/ settle_sync[i][j][m] = 2
    /\ \A m \in tombstones[i] :
        (MsgBucket(m) = b) =>
            \A j \in MsgReplicas(m) \ {i} : fenced_self[i] \/ peer_fenced[i][j] \/ tomb_sync[i][j][m] = 2
    /\ gc_watermark'   = [gc_watermark EXCEPT ![i] = b]
    /\ durable_chunks' = [durable_chunks EXCEPT ![i] = {m \in @ : MsgBucket(m) /= b}]
    /\ tombstones'     = [tombstones EXCEPT ![i] = {m \in @ : MsgBucket(m) /= b}]
    /\ settled_msgs'   = [settled_msgs EXCEPT ![i] = {m \in @ : MsgBucket(m) /= b}]
    /\ handoff_ver'    = [handoff_ver EXCEPT ![i] =
                           [m \in Msgs |-> IF MsgBucket(m) = b THEN 0 ELSE @[m]]]
    /\ settle_sync'    = [settle_sync EXCEPT ![i] =
                           [j \in Nodes |-> [m \in Msgs |-> IF MsgBucket(m) = b THEN 2 ELSE @[j][m]]]]
    /\ tomb_sync'      = [tomb_sync EXCEPT ![i] =
                           [j \in Nodes |-> [m \in Msgs |-> IF MsgBucket(m) = b THEN 2 ELSE @[j][m]]]]
    /\ UNCHANGED <<
        owns, pending_handoff, known_seq,
        permit_vars,
        observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, need_sync,
        probe_sent, peer_fenced, fence_sync,
        sink_vars, env_vars
       >>

-----------------------------------------------------------------------------
(* 5. Crash Suspicion Probe, Generation Takeover & Permit Reclamation      *)

HasActiveSyncTo(i, d) ==
    \/ (pending_handoff[i].active /\ pending_handoff[i].dst = d)
    \/ (pending_permit[i].active /\ pending_permit[i].dst = d /\ pending_permit[i].gen = node_gen[i])
    \/ (EnablePermitConservation /\ HasLocalReadyWork(i) /\ local_permit[i] = 0 /\ need_sync[i][d] /= 2)
    \/ \E m \in settled_msgs[i] : gc_watermark[i] < MsgBucket(m) /\ d \in SettleTargets(i, m) /\ settle_sync[i][d][m] /= 2
    \/ \E m \in tombstones[i] : gc_watermark[i] < MsgBucket(m) /\ d \in MsgReplicas(m) \ {i} /\ tomb_sync[i][d][m] /= 2

\* Purely local health probe when node i awaits progress from suspect candidate d
\* and no outbound sync/retransmit channel to d is already active.
SendProbe(i, d) ==
    /\ EnableFaults
    /\ EnableTakeover
    /\ alive[i]
    /\ ~healing[i]
    /\ ~fenced_self[i]
    /\ d \in CrashableNodes \ {i}
    /\ ~peer_fenced[i][d]
    /\ fence_sync[i][d] = 2
    /\ node_gen[i] = 0
    /\ ~probe_sent[i][d]
    /\ NeedsPeerProgress(i, d)
    /\ ~HasActiveSyncTo(i, d)
    /\ Cardinality(InFlight) + 2 < MaxInFlight
    /\ probe_sent' = [probe_sent EXCEPT ![i][d] = TRUE]
    /\ InFlight'   = InFlight \cup
         {[type |-> "PROBE", src |-> i, dst |-> d, gen |-> node_gen[i],
           need |-> (EnablePermitConservation /\ HasLocalReadyWork(i) /\ local_permit[i] = 0 /\ need_sync[i][d] = 2),
           turn |-> LocalPermitTurn(i), sent |-> permit_sent_seq[i][d]]}
    /\ UNCHANGED <<
        chunk_vars, permit_vars,
        observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, need_sync, settle_sync,
        tomb_sync, peer_fenced, fence_sync,
        sink_vars,
        mature_bucket, cancel_issued, cancelled_pre_mature, drops, dups, crashes, reboots
       >>

\* Zero-Oracle Timeout Fence & Takeover (NEVER inspects alive[d]!):
\* Advances Sink generation 0 -> 1 (once active gen-0 executions drain at Sink),
\* reclaims conserved CMax permits in gen = 1, syncs Sink entity sequence cursors,
\* and takes over unsettled k-replicated chunks shared with fenced peer d.
TimeoutFencePeer(i, d) ==
    /\ EnableFaults
    /\ EnableTakeover
    /\ ~observer_mode[i]
    /\ alive[i]
    /\ ~healing[i]
    /\ ~fenced_self[i]
    /\ d \in CrashableNodes \ {i}
    /\ probe_sent[i][d]
    /\ NeedsPeerProgress(i, d)
    /\ ~peer_fenced[i][d]
    /\ node_gen[i] = 0
    /\ sink_gen = 0
    /\ sink_active = {}
    /\ sink_gen'         = 1
    /\ sink_fenced'      = d
    /\ node_gen'         = [node_gen EXCEPT ![i] = 1]
    /\ known_seq'        = [known_seq EXCEPT ![i] =
                             [e \in Entities |-> Max(@[e], sink_seq[e])]]
    /\ exec_since_grant' = [exec_since_grant EXCEPT ![i] = 0]
    /\ local_permit'     = [local_permit EXCEPT ![i] = CMax]
    /\ node_inflight'    = [node_inflight EXCEPT ![i] = 0]
    /\ permit_sent_seq'  = [permit_sent_seq EXCEPT ![i] = [k \in Nodes |-> 0]]
    /\ permit_recv_seq'  = [permit_recv_seq EXCEPT ![i] = [k \in Nodes |-> 0]]
    /\ pending_permit'   = [pending_permit EXCEPT ![i] = NoPermitXfer]
    /\ last_permit_turn' = [last_permit_turn EXCEPT ![i] = [k \in Nodes |-> -1]]
    /\ pending_handoff'  = [pending_handoff EXCEPT ![i] =
                             IF @.active /\ (@.dst = d \/ @.msg \in settled_msgs[i] \/ MsgBucket(@.msg) <= gc_watermark[i])
                             THEN NoHandoff ELSE @]
    /\ owns'             = [owns EXCEPT ![i] =
                             [m \in Msgs |->
                                 IF MsgBucket(m) <= gc_watermark[i] \/ m \in settled_msgs[i]
                                 THEN FALSE
                                 ELSE IF m \in durable_chunks[i] /\ d \in MsgReplicas(m)
                                 THEN TRUE
                                 ELSE IF pending_handoff[i].active /\ pending_handoff[i].dst = d /\ pending_handoff[i].msg = m
                                 THEN TRUE
                                 ELSE @[m]]]
    /\ probe_sent'       = [probe_sent EXCEPT ![i][d] = FALSE]
    /\ peer_fenced'      = [peer_fenced EXCEPT ![i][d] = TRUE]
    /\ fence_sync'       = [fence_sync EXCEPT ![i] =
                             [k \in Nodes |-> IF k \in Nodes \ {i, d} THEN 0 ELSE 2]]
    /\ obs_ready'        = [obs_ready EXCEPT ![i] = [k \in Nodes |-> FALSE]]
    /\ rx_permit_turn'   = [rx_permit_turn EXCEPT ![i] = [k \in Nodes |-> -1]]
    /\ need_sync'        = [need_sync EXCEPT ![i] = [k \in Nodes |-> 0]]
    /\ settle_sync'      = [settle_sync EXCEPT ![i] =
                             [k \in Nodes |-> [m \in Msgs |->
                                 IF m \in settled_msgs[i] /\ d \in MsgReplicas(m)
                                    /\ k \in SettleTargets(i, m) \ {d}
                                 THEN IF @[k][m] = 2 THEN 0 ELSE @[k][m]
                                 ELSE @[k][m]]]]
    /\ UNCHANGED <<
        durable_chunks, tombstones, settled_msgs, handoff_ver, gc_watermark,
        observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, tomb_sync,
        sink_active, sink_state, sink_prev_state, sink_effect_count, sink_seq, raw_dispatch_count,
        env_vars
       >>

SendFenceNotice(i, k, d) ==
    /\ EnableFaults
    /\ EnableTakeover
    /\ alive[i]
    /\ ~healing[i]
    /\ ~fenced_self[i]
    /\ peer_fenced[i][d]
    /\ k \in Nodes \ {i, d}
    /\ (fence_sync[i][k] = 0 \/ (EnableFaults /\ fence_sync[i][k] = 1))
    /\ Cardinality(InFlight) < MaxInFlight
    /\ fence_sync' = [fence_sync EXCEPT ![i][k] = 1]
    /\ InFlight'   = InFlight \cup
         {[type |-> "FENCE", src |-> i, dst |-> k, dead |-> d,
           gen |-> node_gen[i], kseq |-> known_seq[i]]}
    /\ UNCHANGED <<
        chunk_vars, permit_vars,
        observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, need_sync, settle_sync,
        tomb_sync, probe_sent, peer_fenced,
        sink_vars,
        mature_bucket, cancel_issued, cancelled_pre_mature, drops, dups, crashes, reboots
       >>

\* Post-reboot recovery barrier at the linearizable Sink (once any orphaned pre-crash RPC drains).
\* Never prunes unsettled durable_chunks.
SinkHeal(i) ==
    /\ EnableFaults
    /\ ~observer_mode[i]
    /\ alive[i]
    /\ healing[i]
    /\ ~\E req \in sink_active : req.node = i
    /\ LET is_fenced   == (sink_fenced = i)
           gen_changed == (sink_gen > node_gen[i])
           sink_done   == {m \in Msgs : sink_state[m] /= "Pending"}
           next_settle == {m \in (settled_msgs[i] \cup (sink_done \cap durable_chunks[i])) :
                             MsgBucket(m) > gc_watermark[i]}
       IN
       /\ healing'          = [healing EXCEPT ![i] = FALSE]
       /\ fenced_self'      = [fenced_self EXCEPT ![i] = (@ \/ is_fenced)]
       /\ node_gen'         = [node_gen EXCEPT ![i] = Max(@, sink_gen)]
       /\ exec_since_grant' = [exec_since_grant EXCEPT ![i] = IF is_fenced \/ gen_changed THEN 0 ELSE @]
       /\ local_permit'     = [local_permit EXCEPT ![i] = IF is_fenced \/ gen_changed THEN 0 ELSE @]
       /\ node_inflight'    = [node_inflight EXCEPT ![i] = 0]
       /\ permit_sent_seq'  = [permit_sent_seq EXCEPT ![i] =
                                IF is_fenced \/ gen_changed THEN [k \in Nodes |-> 0] ELSE @]
       /\ permit_recv_seq'  = [permit_recv_seq EXCEPT ![i] =
                                IF is_fenced \/ gen_changed THEN [k \in Nodes |-> 0] ELSE @]
       /\ pending_permit'   = [pending_permit EXCEPT ![i] =
                                IF is_fenced \/ gen_changed THEN NoPermitXfer ELSE @]
       /\ last_permit_turn' = [last_permit_turn EXCEPT ![i] =
                                IF is_fenced \/ gen_changed THEN [k \in Nodes |-> -1] ELSE @]
       /\ pending_handoff'  = [pending_handoff EXCEPT ![i] =
                                IF is_fenced
                                   \/ (@.active /\ (@.msg \in sink_done \/ @.msg \in next_settle \/ MsgBucket(@.msg) <= gc_watermark[i]))
                                   \/ (gen_changed /\ sink_fenced /= 0 /\ @.active /\ @.dst = sink_fenced)
                                THEN NoHandoff ELSE @]
       /\ settled_msgs'     = [settled_msgs EXCEPT ![i] = next_settle]
       /\ owns'             = [owns EXCEPT ![i] =
                                [m \in Msgs |->
                                    IF is_fenced \/ m \in sink_done \/ m \in next_settle \/ MsgBucket(m) <= gc_watermark[i]
                                    THEN FALSE
                                    ELSE IF gen_changed /\ sink_fenced /= 0
                                            /\ m \in durable_chunks[i]
                                            /\ MsgReplicas(m) = {sink_fenced, i}
                                    THEN TRUE
                                    ELSE IF gen_changed /\ sink_fenced /= 0
                                            /\ pending_handoff[i].active /\ pending_handoff[i].dst = sink_fenced
                                            /\ pending_handoff[i].msg = m
                                    THEN TRUE
                                    ELSE @[m]]]
       /\ peer_fenced'      = [peer_fenced EXCEPT ![i] =
                                [k \in Nodes |-> IF ~is_fenced /\ sink_fenced /= 0 /\ k = sink_fenced
                                                 THEN TRUE ELSE @[k]]]
       /\ known_seq'        = [known_seq EXCEPT ![i] =
                                [e \in Entities |-> Max(@[e], sink_seq[e])]]
       /\ obs_ready'        = [obs_ready EXCEPT ![i] =
                                IF is_fenced \/ gen_changed THEN [k \in Nodes |-> FALSE] ELSE @]
       /\ rx_permit_turn'   = [rx_permit_turn EXCEPT ![i] =
                                IF is_fenced \/ gen_changed THEN [k \in Nodes |-> -1] ELSE @]
       /\ need_sync'        = [need_sync EXCEPT ![i] = [k \in Nodes |-> 0]]
       /\ settle_sync'      = [settle_sync EXCEPT ![i] =
                                [k \in Nodes |-> [m \in Msgs |->
                                    IF ~is_fenced /\ m \in next_settle /\ k \in SettleTargets(i, m)
                                    THEN 0 ELSE 2]]]
       /\ tomb_sync'        = [tomb_sync EXCEPT ![i] =
                                [k \in Nodes |-> [m \in Msgs |->
                                    IF ~is_fenced /\ m \in tombstones[i] /\ MsgBucket(m) > gc_watermark[i]
                                       /\ k \in MsgReplicas(m) \ {i}
                                    THEN 0 ELSE 2]]]
    /\ UNCHANGED <<
        durable_chunks, tombstones, handoff_ver, gc_watermark,
        observer_mode, alive, node_epoch, obs_owned,
        probe_sent, fence_sync,
        sink_vars, env_vars
       >>

\* Purely local fence/settlement catchup pull from replica peer j (ZERO sink_* inspection!).
SendRejoinReq(i, j) ==
    /\ EnableFaults
    /\ alive[i]
    /\ ~healing[i]
    /\ i /= j
    /\ (   (fenced_self[i]
            /\ \E m \in durable_chunks[i] :
                /\ m \notin settled_msgs[i]
                /\ j \in MsgReplicas(m))
        \/ (i \in CrashableNodes /\ ~fenced_self[i] /\ ~pending_handoff[i].active /\ node_inflight[i] = 0
            /\ (   \E m \in durable_chunks[i] :
                    /\ m \notin settled_msgs[i]
                    /\ (   ~owns[i][m]
                        \/ m \in tombstones[i]
                        \/ ~CausalReadyLocal(i, m)
                        \/ (EnablePermitConservation /\ local_permit[i] = 0 /\ \A k \in Nodes \ {i} : need_sync[i][k] = 2))
                    /\ j \in MsgReplicas(m)
                \/ gc_watermark[i] < mature_bucket)))
    /\ Cardinality(InFlight) + 2 < MaxInFlight
    /\ InFlight' = InFlight \cup
         {[type      |-> "REJOIN_REQ",
           src       |-> i,
           dst       |-> j,
           wm        |-> gc_watermark[i],
           fenced    |-> fenced_self[i],
           unsettled |-> (durable_chunks[i] \ settled_msgs[i])]}
    /\ UNCHANGED <<chunk_vars, permit_vars, gossip_vars, sink_vars,
                   mature_bucket, cancel_issued, cancelled_pre_mature, drops, dups, crashes, reboots>>

-----------------------------------------------------------------------------
(* 6. Wire Packet Delivery (Pure Local State Update at Receiver dst)       *)

\* Pull from any peer even when it has never fenced the requester.
SendRecoverySyncReq(i, j) ==
    /\ observer_mode[i] /\ alive[i] /\ i /= j
    /\ need_sync[i][j] /= 2
    /\ Cardinality(InFlight) < MaxInFlight
    /\ InFlight' = InFlight \cup {[type |-> "RECOVERY_SYNC_REQ", src |-> i, dst |-> j]}
    /\ UNCHANGED <<chunk_vars, permit_vars, gossip_vars, sink_vars,
                   mature_bucket, cancel_issued, cancelled_pre_mature, drops, dups, crashes, reboots>>

RecoverySnapshot(j, i) ==
    LET shared == {m \in durable_chunks[j] : i \in MsgReplicas(m) /\ MsgBucket(m) > gc_watermark[j]}
    IN [type |-> "RECOVERY_SYNC_SNAP", src |-> j, dst |-> i, gen |-> node_gen[j],
        wm |-> gc_watermark[j], kseq |-> known_seq[j], chunks |-> shared, tombs |-> tombstones[j] \cap shared]

\* A peer watermark covers its own replica set only. Accumulate partial replies.
\* During observation need_sync tracks responding peers. SinkHeal resets it
\* and rebuilds outbound sync obligations before ordinary writes resume.
ApplyRecoverySync(i, pkt) ==
    LET fresh == {m \in pkt.chunks : MsgBucket(m) > Max(pkt.wm, gc_watermark[i])}
        restored == durable_chunks[i] \cup fresh
        complete == \A m \in Msgs : i \in MsgReplicas(m) =>
                       (m \in restored \/ sink_seq[MsgEntity(m)] >= MsgSeq(m))
    IN /\ durable_chunks' = [durable_chunks EXCEPT ![i] = restored]
       /\ tombstones' = [tombstones EXCEPT ![i] = @ \cup (pkt.tombs \cap fresh)]
       /\ known_seq' = [known_seq EXCEPT ![i] =
                         [e \in Entities |-> Max(@[e], Max(pkt.kseq[e], sink_seq[e]))]]
       /\ observer_mode' = [observer_mode EXCEPT ![i] = ~complete]
       /\ need_sync' = [need_sync EXCEPT ![i][pkt.src] = 2]
       /\ node_gen' = [node_gen EXCEPT ![i] = Max(pkt.gen, sink_gen)]
       /\ fenced_self' = [fenced_self EXCEPT ![i] = (@ \/ sink_fenced = i)]
       /\ UNCHANGED <<settled_msgs, owns, handoff_ver, pending_handoff, gc_watermark,
                      exec_since_grant, local_permit, node_inflight, permit_sent_seq, permit_recv_seq,
                      pending_permit, last_permit_turn, alive, healing, node_epoch, obs_owned, obs_ready,
                      rx_permit_turn, settle_sync, tomb_sync, probe_sent, peer_fenced, fence_sync,
                      sink_vars, mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots>>

ApplyPacket(pkt, base_wire, next_dups) ==
    LET dst == pkt.dst
        src == pkt.src
    IN
    IF ~alive[dst] \/ (observer_mode[dst] /\ pkt.type /= "RECOVERY_SYNC_SNAP")
       \/ (pkt.type = "RECOVERY_SYNC_SNAP" /\ ~observer_mode[dst])
    THEN \* Discard traffic outside the current receiver lifecycle.
         /\ InFlight' = base_wire
         /\ dups'     = next_dups
         /\ UNCHANGED <<chunk_vars, permit_vars, gossip_vars, sink_vars,
                        mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots>>
    ELSE CASE pkt.type = "RECOVERY_SYNC_REQ" ->
            /\ InFlight' = IF healing[dst] \/ fenced_self[dst] THEN base_wire
                           ELSE base_wire \cup {RecoverySnapshot(dst, src)}
            /\ dups' = next_dups
            /\ UNCHANGED <<chunk_vars, permit_vars, gossip_vars, sink_vars,
                           mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots>>
         [] pkt.type = "RECOVERY_SYNC_SNAP" ->
            /\ InFlight' = base_wire /\ dups' = next_dups
            /\ ApplyRecoverySync(dst, pkt)
         [] pkt.type = "HANDOFF" ->
            IF peer_fenced[dst][src]
            THEN /\ InFlight' = base_wire \cup {MakeRejoinSync(dst, src)}
                 /\ dups'     = next_dups
                 /\ UNCHANGED <<chunk_vars, permit_vars, gossip_vars, sink_vars,
                                mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots>>
            ELSE LET m         == pkt.msg
                     stale_bkt == (EnableSafeGC /\ MsgBucket(m) <= gc_watermark[dst])
                     ack       == [type |-> "HANDOFF_ACK", src |-> dst, dst |-> src, msg |-> m, ver |-> pkt.ver]
                 IN
                 /\ IF stale_bkt
                    THEN \* Safe Whole-Bucket GC watermark drops late wire duplicate!
                         UNCHANGED <<durable_chunks, owns, handoff_ver>>
                    ELSE IF ~fenced_self[dst] /\ pkt.ver > handoff_ver[dst][m] /\ m \notin settled_msgs[dst]
                    THEN /\ durable_chunks' = [durable_chunks EXCEPT ![dst] = @ \cup {m}]
                         /\ owns'           = [owns EXCEPT ![dst][m] = TRUE]
                         /\ handoff_ver'    = [handoff_ver EXCEPT ![dst][m] = pkt.ver]
                    ELSE UNCHANGED <<durable_chunks, owns, handoff_ver>>
                 /\ InFlight' = base_wire \cup {ack}
                 /\ dups'     = next_dups
                 /\ UNCHANGED <<
                     tombstones, settled_msgs, pending_handoff, gc_watermark, known_seq,
                     permit_vars, gossip_vars, sink_vars,
                     mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots
                    >>

         [] pkt.type = "HANDOFF_ACK" ->
            /\ IF pending_handoff[dst].active
                  /\ pending_handoff[dst].dst = src
                  /\ pending_handoff[dst].msg = pkt.msg
                  /\ pending_handoff[dst].ver = pkt.ver
               THEN /\ pending_handoff' = [pending_handoff EXCEPT ![dst] = NoHandoff]
                    /\ probe_sent'      = [probe_sent EXCEPT ![dst][src] = FALSE]
               ELSE UNCHANGED <<pending_handoff, probe_sent>>
            /\ InFlight' = base_wire
            /\ dups'     = next_dups
            /\ UNCHANGED <<
                durable_chunks, tombstones, settled_msgs, owns, handoff_ver, gc_watermark, known_seq,
                permit_vars,
                observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, need_sync, settle_sync,
                tomb_sync, peer_fenced, fence_sync,
                sink_vars,
                mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots
               >>

         [] pkt.type = "NEED_PERMIT" ->
            /\ IF peer_fenced[dst][src]
               THEN /\ UNCHANGED <<obs_ready, rx_permit_turn>>
                    /\ InFlight' = base_wire \cup {MakeRejoinSync(dst, src)}
               ELSE IF pkt.gen = node_gen[dst] /\ ~healing[dst] /\ ~fenced_self[dst]
               THEN IF pkt.sent >= permit_recv_seq[dst][src]
                       /\ (IF EnablePermitTurnDedup THEN pkt.turn > rx_permit_turn[dst][src] ELSE TRUE)
                    THEN /\ obs_ready'      = [obs_ready EXCEPT ![dst][src] = TRUE]
                         /\ rx_permit_turn' = [rx_permit_turn EXCEPT ![dst][src] = pkt.turn]
                         /\ InFlight'       = base_wire \cup
                              {[type |-> "NEED_ACK", src |-> dst, dst |-> src,
                                gen |-> pkt.gen, turn |-> pkt.turn]}
                    ELSE IF pkt.sent >= permit_recv_seq[dst][src] /\ pkt.turn = rx_permit_turn[dst][src]
                    THEN /\ UNCHANGED <<obs_ready, rx_permit_turn>>
                         /\ InFlight'       = base_wire \cup
                              {[type |-> "NEED_ACK", src |-> dst, dst |-> src,
                                gen |-> pkt.gen, turn |-> pkt.turn]}
                    ELSE /\ UNCHANGED <<obs_ready, rx_permit_turn>>
                         /\ InFlight'       = base_wire
               ELSE IF pkt.gen < node_gen[dst] /\ ~healing[dst] /\ ~fenced_self[dst]
                       /\ \E d \in CrashableNodes : peer_fenced[dst][d] /\ d /= src
               THEN /\ UNCHANGED <<obs_ready, rx_permit_turn>>
                    /\ LET d == CHOOSE d \in CrashableNodes : peer_fenced[dst][d] /\ d /= src IN
                       InFlight' = base_wire \cup
                         {[type |-> "FENCE", src |-> dst, dst |-> src, dead |-> d,
                           gen |-> node_gen[dst], kseq |-> known_seq[dst]]}
               ELSE /\ UNCHANGED <<obs_ready, rx_permit_turn>>
                    /\ InFlight' = base_wire
            /\ dups' = next_dups
            /\ UNCHANGED <<
                chunk_vars, permit_vars,
                observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, need_sync, settle_sync,
                tomb_sync, probe_sent, peer_fenced, fence_sync,
                sink_vars,
                mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots
               >>

         [] pkt.type = "NEED_ACK" ->
            /\ IF pkt.gen = node_gen[dst] /\ pkt.turn = LocalPermitTurn(dst) /\ need_sync[dst][src] = 1
               THEN /\ need_sync'  = [need_sync EXCEPT ![dst][src] = 2]
                    /\ probe_sent' = [probe_sent EXCEPT ![dst][src] = FALSE]
               ELSE UNCHANGED <<need_sync, probe_sent>>
            /\ InFlight' = base_wire
            /\ dups'     = next_dups
            /\ UNCHANGED <<
                chunk_vars, permit_vars,
                observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, settle_sync,
                tomb_sync, peer_fenced, fence_sync,
                sink_vars,
                mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots
               >>

         [] pkt.type = "PERMIT" ->
            /\ IF peer_fenced[dst][src]
               THEN /\ UNCHANGED <<exec_since_grant, local_permit, permit_recv_seq, obs_ready, need_sync>>
                    /\ InFlight' = base_wire \cup {MakeRejoinSync(dst, src)}
               ELSE IF pkt.gen = node_gen[dst] /\ ~healing[dst] /\ ~fenced_self[dst]
               THEN LET fresh  == (pkt.seq > permit_recv_seq[dst][src])
                        new_p  == IF fresh THEN local_permit[dst] + 1 ELSE local_permit[dst]
                        next_r == Max(permit_recv_seq[dst][src], pkt.seq)
                        next_t == LocalPermitTurn(dst) - permit_recv_seq[dst][src] + next_r
                        ack    == [type |-> "PERMIT_ACK", src |-> dst, dst |-> src,
                                   gen |-> pkt.gen, seq |-> pkt.seq,
                                   ready |-> (HasLocalReadyWork(dst) /\ new_p = 0),
                                   turn |-> next_t]
                    IN
                    /\ exec_since_grant' = [exec_since_grant EXCEPT ![dst] = IF fresh THEN 0 ELSE @]
                    /\ local_permit'    = [local_permit EXCEPT ![dst] = new_p]
                    /\ permit_recv_seq' = [permit_recv_seq EXCEPT ![dst][src] = next_r]
                    /\ obs_ready'       = IF fresh
                                          THEN [obs_ready EXCEPT ![dst][src] = FALSE]
                                          ELSE obs_ready
                    /\ need_sync'       = [need_sync EXCEPT ![dst] =
                                            IF fresh THEN [k \in Nodes |-> 0] ELSE @]
                    /\ InFlight'        = base_wire \cup {ack}
               ELSE IF pkt.gen < node_gen[dst] /\ ~healing[dst] /\ ~fenced_self[dst]
                       /\ \E d \in CrashableNodes : peer_fenced[dst][d] /\ d /= src
               THEN /\ UNCHANGED <<exec_since_grant, local_permit, permit_recv_seq, obs_ready, need_sync>>
                    /\ LET d == CHOOSE d \in CrashableNodes : peer_fenced[dst][d] /\ d /= src IN
                       InFlight' = base_wire \cup
                         {[type |-> "FENCE", src |-> dst, dst |-> src, dead |-> d,
                           gen |-> node_gen[dst], kseq |-> known_seq[dst]]}
               ELSE /\ UNCHANGED <<exec_since_grant, local_permit, permit_recv_seq, obs_ready, need_sync>>
                    /\ InFlight' = base_wire
            /\ dups' = next_dups
            /\ UNCHANGED <<
                chunk_vars,
                node_gen, node_inflight, permit_sent_seq, pending_permit, last_permit_turn,
                observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, rx_permit_turn, settle_sync, tomb_sync,
                probe_sent, peer_fenced, fence_sync,
                sink_vars,
                mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots
               >>

         [] pkt.type = "PERMIT_ACK" ->
            /\ IF pending_permit[dst].active
                  /\ pending_permit[dst].dst = src
                  /\ pending_permit[dst].gen = pkt.gen
                  /\ pending_permit[dst].seq = pkt.seq
               THEN LET newer == IF EnablePermitTurnDedup
                                 THEN pkt.turn > rx_permit_turn[dst][src]
                                 ELSE TRUE
                    IN
                    /\ pending_permit' = [pending_permit EXCEPT ![dst] = NoPermitXfer]
                    /\ obs_ready'      = [obs_ready EXCEPT ![dst][src] =
                                           IF newer THEN pkt.ready ELSE @]
                    /\ rx_permit_turn' = [rx_permit_turn EXCEPT ![dst][src] =
                                           IF pkt.ready /\ newer THEN pkt.turn ELSE @]
                    /\ probe_sent'     = [probe_sent EXCEPT ![dst][src] = FALSE]
               ELSE UNCHANGED <<pending_permit, obs_ready, rx_permit_turn, probe_sent>>
            /\ InFlight' = base_wire
            /\ dups'     = next_dups
            /\ UNCHANGED <<
                chunk_vars,
                exec_since_grant, node_gen, local_permit, node_inflight, permit_sent_seq, permit_recv_seq, last_permit_turn,
                observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, need_sync, settle_sync,
                tomb_sync, peer_fenced, fence_sync,
                sink_vars,
                mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots
               >>

         [] pkt.type = "TOMB" ->
            IF peer_fenced[dst][src]
            THEN /\ InFlight' = base_wire \cup {MakeRejoinSync(dst, src)}
                 /\ dups'     = next_dups
                 /\ UNCHANGED <<chunk_vars, permit_vars, gossip_vars, sink_vars,
                                mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots>>
            ELSE LET m         == pkt.msg
                     stale_bkt == (EnableSafeGC /\ MsgBucket(m) <= gc_watermark[dst])
                     ack       == [type |-> "TOMB_ACK", src |-> dst, dst |-> src, msg |-> m]
                 IN
                 /\ IF stale_bkt
                    THEN UNCHANGED <<tombstones, cancelled_pre_mature>>
                    ELSE /\ tombstones' = [tombstones EXCEPT ![dst] = @ \cup {m}]
                         /\ LET all_rep == \A k \in MsgReplicas(m) : (k = dst \/ m \in tombstones[k])
                            IN  cancelled_pre_mature' = [cancelled_pre_mature EXCEPT ![m] =
                                                          (@ \/ (mature_bucket < MsgBucket(m) /\ all_rep))]
                 /\ InFlight' = base_wire \cup {ack}
                 /\ dups'     = next_dups
                 /\ UNCHANGED <<
                     durable_chunks, settled_msgs, owns, handoff_ver, pending_handoff, gc_watermark, known_seq,
                     permit_vars, gossip_vars, sink_vars,
                     mature_bucket, cancel_issued, drops, crashes, reboots
                    >>

         [] pkt.type = "TOMB_ACK" ->
            /\ IF tomb_sync[dst][src][pkt.msg] = 1
               THEN /\ tomb_sync'  = [tomb_sync EXCEPT ![dst][src][pkt.msg] = 2]
                    /\ probe_sent' = [probe_sent EXCEPT ![dst][src] = FALSE]
               ELSE UNCHANGED <<tomb_sync, probe_sent>>
            /\ InFlight' = base_wire
            /\ dups'     = next_dups
            /\ UNCHANGED <<
                chunk_vars, permit_vars,
                observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, need_sync, settle_sync,
                peer_fenced, fence_sync,
                sink_vars,
                mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots
               >>

         [] pkt.type = "SETTLE" ->
            IF peer_fenced[dst][src]
            THEN /\ InFlight' = base_wire \cup {MakeRejoinSync(dst, src)}
                 /\ dups'     = next_dups
                 /\ UNCHANGED <<chunk_vars, permit_vars, gossip_vars, sink_vars,
                                mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots>>
            ELSE LET m       == pkt.msg
                     e       == MsgEntity(m)
                     ack     == [type |-> "SETTLE_ACK", src |-> dst, dst |-> src, msg |-> m]
                     clr_hof == (pending_handoff[dst].active /\ pending_handoff[dst].msg = m)
                 IN
                 /\ IF m \in durable_chunks[dst] /\ (IF EnableSafeGC THEN MsgBucket(m) > gc_watermark[dst] ELSE TRUE)
                    THEN /\ settled_msgs' = [settled_msgs EXCEPT ![dst] = @ \cup {m}]
                         /\ owns'         = [owns EXCEPT ![dst][m] = FALSE]
                    ELSE UNCHANGED <<settled_msgs, owns>>
                 /\ pending_handoff' = IF clr_hof THEN [pending_handoff EXCEPT ![dst] = NoHandoff] ELSE pending_handoff
                 /\ probe_sent'      = IF clr_hof
                                       THEN [probe_sent EXCEPT ![dst][pending_handoff[dst].dst] = FALSE]
                                       ELSE probe_sent
                 /\ known_seq' = [known_seq EXCEPT ![dst][e] = Max(@, MsgSeq(m))]
                 /\ InFlight'  = base_wire \cup {ack}
                 /\ dups'      = next_dups
                 /\ UNCHANGED <<
                     durable_chunks, tombstones, handoff_ver, gc_watermark,
                     permit_vars,
                     observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, need_sync, settle_sync,
                     tomb_sync, peer_fenced, fence_sync,
                     sink_vars,
                     mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots
                    >>

         [] pkt.type = "SETTLE_ACK" ->
            /\ IF settle_sync[dst][src][pkt.msg] = 1
               THEN /\ settle_sync' = [settle_sync EXCEPT ![dst][src][pkt.msg] = 2]
                    /\ probe_sent'  = [probe_sent EXCEPT ![dst][src] = FALSE]
               ELSE UNCHANGED <<settle_sync, probe_sent>>
            /\ InFlight' = base_wire
            /\ dups'     = next_dups
            /\ UNCHANGED <<
                chunk_vars, permit_vars,
                observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, need_sync, tomb_sync,
                peer_fenced, fence_sync,
                sink_vars,
                mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots
               >>

         [] pkt.type = "PROBE" ->
            /\ IF ~healing[dst] /\ ~fenced_self[dst]
               THEN LET arm == /\ pkt.need
                               /\ pkt.gen = node_gen[dst]
                               /\ ~peer_fenced[dst][src]
                               /\ pkt.sent >= permit_recv_seq[dst][src]
                               /\ (IF EnablePermitTurnDedup THEN pkt.turn > rx_permit_turn[dst][src] ELSE TRUE)
                    IN
                    /\ obs_ready'      = IF arm
                                         THEN [obs_ready EXCEPT ![dst][src] = TRUE]
                                         ELSE obs_ready
                    /\ rx_permit_turn' = IF arm
                                         THEN [rx_permit_turn EXCEPT ![dst][src] = pkt.turn]
                                         ELSE rx_permit_turn
                    /\ InFlight'       = base_wire \cup {[type |-> "PROBE_ACK", src |-> dst, dst |-> src]}
               ELSE /\ UNCHANGED <<obs_ready, rx_permit_turn>>
                    /\ InFlight'       = base_wire
            /\ dups' = next_dups
            /\ UNCHANGED <<
                chunk_vars, permit_vars,
                observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, need_sync, settle_sync,
                tomb_sync, probe_sent, peer_fenced, fence_sync,
                sink_vars,
                mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots
               >>

         [] pkt.type = "PROBE_ACK" ->
            /\ probe_sent' = [probe_sent EXCEPT ![dst][src] = FALSE]
            /\ InFlight'   = base_wire
            /\ dups'       = next_dups
            /\ UNCHANGED <<
                chunk_vars, permit_vars,
                observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, need_sync, settle_sync,
                tomb_sync, peer_fenced, fence_sync,
                sink_vars,
                mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots
               >>

         [] pkt.type = "FENCE" ->
            LET d           == pkt.dead
                merged_kseq == [e \in Entities |-> Max(known_seq[dst][e], pkt.kseq[e])]
                next_kseq   == IF dst /= d THEN merged_kseq ELSE known_seq[dst]
                ack         == [type |-> "FENCE_ACK", src |-> dst, dst |-> src, kseq |-> next_kseq]
            IN
            /\ known_seq' = [known_seq EXCEPT ![dst] = next_kseq]
            /\ IF node_gen[dst] < pkt.gen /\ dst /= d
               THEN /\ node_gen'         = [node_gen EXCEPT ![dst] = pkt.gen]
                    /\ exec_since_grant' = [exec_since_grant EXCEPT ![dst] = 0]
                    /\ local_permit'     = [local_permit EXCEPT ![dst] = 0]
                    /\ node_inflight'    = [node_inflight EXCEPT ![dst] = 0]
                    /\ permit_sent_seq'  = [permit_sent_seq EXCEPT ![dst] = [k \in Nodes |-> 0]]
                    /\ permit_recv_seq'  = [permit_recv_seq EXCEPT ![dst] = [k \in Nodes |-> 0]]
                    /\ pending_permit'   = [pending_permit EXCEPT ![dst] = NoPermitXfer]
                    /\ last_permit_turn' = [last_permit_turn EXCEPT ![dst] = [k \in Nodes |-> -1]]
                    /\ pending_handoff'  = [pending_handoff EXCEPT ![dst] =
                                             IF @.active /\ (@.dst = d \/ @.msg \in settled_msgs[dst] \/ MsgBucket(@.msg) <= gc_watermark[dst])
                                             THEN NoHandoff ELSE @]
                    /\ owns'             = [owns EXCEPT ![dst] =
                                             [m \in Msgs |->
                                                 IF MsgBucket(m) <= gc_watermark[dst] \/ m \in settled_msgs[dst]
                                                 THEN FALSE
                                                 ELSE IF m \in durable_chunks[dst]
                                                         /\ MsgReplicas(m) = {d, dst}
                                                 THEN TRUE
                                                 ELSE IF pending_handoff[dst].active /\ pending_handoff[dst].dst = d
                                                         /\ pending_handoff[dst].msg = m
                                                 THEN TRUE
                                                 ELSE @[m]]]
                    /\ peer_fenced'      = [peer_fenced EXCEPT ![dst][d] = TRUE]
                    /\ probe_sent'       = [probe_sent EXCEPT ![dst][d] = FALSE]
                    /\ obs_ready'        = [obs_ready EXCEPT ![dst] = [k \in Nodes |-> FALSE]]
                    /\ rx_permit_turn'   = [rx_permit_turn EXCEPT ![dst] = [k \in Nodes |-> -1]]
                    /\ need_sync'        = [need_sync EXCEPT ![dst] = [k \in Nodes |-> 0]]
                    /\ settle_sync'      = [settle_sync EXCEPT ![dst] =
                                             [k \in Nodes |-> [m \in Msgs |->
                                                 IF m \in settled_msgs[dst] /\ d \in MsgReplicas(m)
                                                    /\ k \in SettleTargets(dst, m) \ {d}
                                                 THEN IF @[k][m] = 2 THEN 0 ELSE @[k][m]
                                                 ELSE @[k][m]]]]
               ELSE UNCHANGED <<exec_since_grant, node_gen, local_permit, node_inflight, permit_sent_seq, permit_recv_seq,
                                pending_permit, last_permit_turn, pending_handoff, owns, peer_fenced, probe_sent,
                                obs_ready, rx_permit_turn, need_sync, settle_sync>>
            /\ InFlight' = base_wire \cup {ack}
            /\ dups'     = next_dups
            /\ UNCHANGED <<
                durable_chunks, tombstones, settled_msgs, handoff_ver, gc_watermark,
                observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, tomb_sync,
                fence_sync,
                sink_vars,
                mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots
               >>

         [] pkt.type = "FENCE_ACK" ->
            /\ known_seq' = [known_seq EXCEPT ![dst] =
                              [e \in Entities |-> Max(@[e], pkt.kseq[e])]]
            /\ IF fence_sync[dst][src] = 1
               THEN fence_sync' = [fence_sync EXCEPT ![dst][src] = 2]
               ELSE UNCHANGED fence_sync
            /\ InFlight' = base_wire
            /\ dups'     = next_dups
            /\ UNCHANGED <<
                durable_chunks, tombstones, settled_msgs, owns, handoff_ver, pending_handoff, gc_watermark,
                permit_vars,
                observer_mode, alive, healing, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, need_sync, settle_sync,
                tomb_sync, probe_sent, peer_fenced,
                sink_vars,
                mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots
               >>

         [] pkt.type = "REJOIN_REQ" ->
            /\ IF ~healing[dst]
                  /\ ~fenced_self[dst]
                  /\ peer_fenced[dst][src]
                  /\ (   ~pkt.fenced
                      \/ \E m \in pkt.unsettled :
                          \/ m \in settled_msgs[dst]
                          \/ (dst \in MsgReplicas(m) /\ MsgBucket(m) <= gc_watermark[dst]))
               THEN InFlight' = base_wire \cup {MakeRejoinSync(dst, src)}
               ELSE InFlight' = base_wire
            /\ dups' = next_dups
            /\ UNCHANGED <<
                chunk_vars, permit_vars, gossip_vars, sink_vars,
                mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots
               >>

         \* Safe Rejoin Sync: NEVER deletes unsettled durable_chunks[dst] based on a non-replica
         \* peer's local gc_watermark! Only marks chunks confirmed settled by a replica peer
         \* (m \in pkt.settled or src \in MsgReplicas(m) with MsgBucket(m) <= pkt.wm), allowing
         \* WholeBucketGC(dst, b) to unlink bucket b once all local durable chunks of b settle.
         [] pkt.type = "REJOIN_SYNC" ->
            LET confirmed == {m \in durable_chunks[dst] :
                                /\ (IF EnableSafeGC THEN MsgBucket(m) > gc_watermark[dst] ELSE TRUE)
                                /\ (   m \in pkt.settled
                                    \/ (src \in MsgReplicas(m) /\ MsgBucket(m) <= pkt.wm))}
            IN
            /\ fenced_self'      = [fenced_self EXCEPT ![dst] = TRUE]
            /\ node_gen'         = [node_gen EXCEPT ![dst] = Max(@, pkt.gen)]
            /\ known_seq'        = [known_seq EXCEPT ![dst] =
                                     [e \in Entities |-> Max(@[e], pkt.kseq[e])]]
            /\ settled_msgs'     = [settled_msgs EXCEPT ![dst] = @ \cup confirmed]
            /\ exec_since_grant' = [exec_since_grant EXCEPT ![dst] = 0]
            /\ local_permit'     = [local_permit EXCEPT ![dst] = 0]
            /\ node_inflight'    = [node_inflight EXCEPT ![dst] = 0]
            /\ permit_sent_seq'  = [permit_sent_seq EXCEPT ![dst] = [k \in Nodes |-> 0]]
            /\ permit_recv_seq'  = [permit_recv_seq EXCEPT ![dst] = [k \in Nodes |-> 0]]
            /\ pending_permit'   = [pending_permit EXCEPT ![dst] = NoPermitXfer]
            /\ last_permit_turn' = [last_permit_turn EXCEPT ![dst] = [k \in Nodes |-> -1]]
            /\ pending_handoff'  = [pending_handoff EXCEPT ![dst] = NoHandoff]
            /\ owns'             = [owns EXCEPT ![dst] = [m \in Msgs |-> FALSE]]
            /\ obs_ready'        = [obs_ready EXCEPT ![dst] = [k \in Nodes |-> FALSE]]
            /\ rx_permit_turn'   = [rx_permit_turn EXCEPT ![dst] = [k \in Nodes |-> -1]]
            /\ need_sync'        = [need_sync EXCEPT ![dst] = [k \in Nodes |-> 0]]
            /\ settle_sync'      = [settle_sync EXCEPT ![dst] = [k \in Nodes |-> [m \in Msgs |-> 2]]]
            /\ tomb_sync'        = [tomb_sync EXCEPT ![dst] = [k \in Nodes |-> [m \in Msgs |-> 2]]]
            /\ probe_sent'       = [probe_sent EXCEPT ![dst] = [k \in Nodes |-> FALSE]]
            /\ InFlight'         = base_wire
            /\ dups'             = next_dups
            /\ UNCHANGED <<
                durable_chunks, tombstones, handoff_ver, gc_watermark,
                observer_mode, alive, healing, node_epoch, obs_owned,
                peer_fenced, fence_sync,
                sink_vars,
                mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots
               >>

         [] OTHER ->
            /\ InFlight' = base_wire
            /\ dups'     = next_dups
            /\ UNCHANGED <<chunk_vars, permit_vars, gossip_vars, sink_vars,
                           mature_bucket, cancel_issued, cancelled_pre_mature, drops, crashes, reboots>>

DeliverPacket(pkt) ==
    /\ pkt \in InFlight
    /\ ApplyPacket(pkt, InFlight \ {pkt}, dups)

-----------------------------------------------------------------------------
(* 7. Adversarial Network & Crash/Reboot Fault Actions                     *)

DropPacket(pkt) ==
    /\ EnableFaults
    /\ pkt \in InFlight
    /\ drops < MaxDrops
    /\ InFlight' = InFlight \ {pkt}
    /\ drops'    = drops + 1
    /\ UNCHANGED <<chunk_vars, permit_vars, gossip_vars, sink_vars,
                   mature_bucket, cancel_issued, cancelled_pre_mature, dups, crashes, reboots>>

DeliverDuplicate(pkt) ==
    /\ EnableFaults
    /\ pkt \in InFlight
    /\ dups < MaxDups
    /\ Cardinality(InFlight) < MaxInFlight
    /\ ApplyPacket(pkt, InFlight, dups + 1)

\* CrashNode wipes volatile RAM (in-flight count, volatile syncs/probes) while durable
\* WAL state (durable_chunks, tombstones, settled_msgs, owns, gc_watermark, local_permit,
\* permit_sent_seq, permit_recv_seq, pending_permit, obs_ready, rx_permit_turn) survives
\* on local storage. RebootNode is UNFAIR so TLC checks both permanent node loss
\* (f = 1 permanent crash) and crash-reboot recovery!
CrashNode(i) ==
    /\ EnableFaults
    /\ i \in CrashableNodes
    /\ alive[i]
    /\ crashes < MaxCrashes
    /\ crashes'          = crashes + 1
    /\ alive'            = [alive EXCEPT ![i] = FALSE]
    /\ healing'          = [healing EXCEPT ![i] = FALSE]
    /\ node_inflight'    = [node_inflight EXCEPT ![i] = 0]
    /\ need_sync'        = [need_sync EXCEPT ![i] = [j \in Nodes |-> 0]]
    /\ settle_sync'      = [settle_sync EXCEPT ![i] =
                             [j \in Nodes |-> [m \in Msgs |->
                                 IF ~fenced_self[i] /\ m \in settled_msgs[i] /\ j \in SettleTargets(i, m)
                                 THEN 0 ELSE 2]]]
    /\ tomb_sync'        = [tomb_sync EXCEPT ![i] =
                             [j \in Nodes |-> [m \in Msgs |->
                                 IF ~fenced_self[i] /\ m \in tombstones[i] /\ j \in MsgReplicas(m) \ {i}
                                 THEN 0 ELSE 2]]]
    /\ probe_sent'       = [probe_sent EXCEPT ![i] = [j \in Nodes |-> FALSE]]
    /\ UNCHANGED <<
        chunk_vars,
        exec_since_grant, node_gen, local_permit, permit_sent_seq, permit_recv_seq, pending_permit, last_permit_turn,
        observer_mode, fenced_self, node_epoch, obs_owned, obs_ready, rx_permit_turn, peer_fenced, fence_sync,
        sink_vars,
        InFlight, mature_bucket, cancel_issued, cancelled_pre_mature, drops, dups, reboots
       >>

RebootNode(i) ==
    /\ EnableFaults
    /\ ~alive[i]
    /\ reboots < MaxReboots
    \* Cold recovery loses data, never outstanding rights. Drain old RPCs first.
    /\ i \in ColdRestartNodes =>
        /\ ~\E req \in sink_active : req.node = i
        /\ local_permit[i] = 0 \/ sink_fenced = i
        /\ ~pending_handoff[i].active /\ ~pending_permit[i].active
    /\ observer_mode' = [observer_mode EXCEPT ![i] = (i \in ColdRestartNodes /\ EnableObserverGuard)]
    /\ IF i \in ColdRestartNodes
       THEN /\ durable_chunks' = [durable_chunks EXCEPT ![i] = {}]
            /\ tombstones' = [tombstones EXCEPT ![i] = {}]
            /\ settled_msgs' = [settled_msgs EXCEPT ![i] = {}]
            /\ local_permit' = [local_permit EXCEPT ![i] = 0]
            /\ exec_since_grant' = [exec_since_grant EXCEPT ![i] = 0]
       ELSE UNCHANGED <<durable_chunks, tombstones, settled_msgs, local_permit, exec_since_grant>>
    /\ reboots'    = reboots + 1
    /\ alive'      = [alive EXCEPT ![i] = TRUE]
    /\ healing'    = [healing EXCEPT ![i] = TRUE]
    /\ node_epoch' = [node_epoch EXCEPT ![i] = @ + 1]
    /\ UNCHANGED <<
        owns, handoff_ver, pending_handoff, gc_watermark, known_seq,
        node_gen, node_inflight, permit_sent_seq, permit_recv_seq, pending_permit, last_permit_turn,
        fenced_self, obs_owned, obs_ready, rx_permit_turn, need_sync, settle_sync, tomb_sync,
        probe_sent, peer_fenced, fence_sync,
        sink_vars,
        InFlight, mature_bucket, cancel_issued, cancelled_pre_mature, drops, dups, crashes
       >>

-----------------------------------------------------------------------------
(* Complete Transition Relation & Pure WF_vars Fair Specification          *)

ReqPacketTypes   == {"RECOVERY_SYNC_REQ", "HANDOFF", "NEED_PERMIT", "PERMIT", "TOMB", "SETTLE", "FENCE"}
AckPacketTypes   == {"RECOVERY_SYNC_SNAP", "HANDOFF_ACK", "NEED_ACK", "PERMIT_ACK", "TOMB_ACK", "SETTLE_ACK", "FENCE_ACK", "REJOIN_SYNC"}
ProbePacketTypes == {"PROBE", "PROBE_ACK", "REJOIN_REQ"}

NodeForwardStep(i) ==
    \/ \E j \in Nodes, m \in Msgs : InitiateHandoff(i, j, m)
    \/ \E j \in Nodes : InitiatePermitTransfer(i, j)
    \/ \E m \in Msgs : StartExec(i, m)
    \/ \E m \in Msgs : SuppressCancelled(i, m)
    \/ \E b \in Buckets : WholeBucketGC(i, b)
    \/ \E d \in CrashableNodes : TimeoutFencePeer(i, d)
    \/ SinkHeal(i)

NodeSyncStep(i, j) ==
    \/ RetransmitHandoff(i, j)
    \/ SendNeedPermit(i, j)
    \/ RetransmitPermit(i, j)
    \/ \E m \in Msgs : SendTombstone(i, j, m)
    \/ \E m \in Msgs : SendSettle(i, j, m)
    \/ \E d \in CrashableNodes : SendFenceNotice(i, j, d)

NodeControlStep(i, j) ==
    \/ (j \in CrashableNodes /\ SendProbe(i, j))
    \/ SendRejoinReq(i, j)

NodeForwardAll == \E i \in Nodes : NodeForwardStep(i)
NodeSyncAll    == \E i, j \in Nodes : NodeSyncStep(i, j)
NodeControlAll == \E i, j \in Nodes : NodeControlStep(i, j)

SinkProgressStep ==
    \E req \in sink_active : FinishExec(req)

DeliverReqStep ==
    \E pkt \in InFlight :
        /\ pkt.type \in ReqPacketTypes
        /\ DeliverPacket(pkt)

DeliverAckStep ==
    \E pkt \in InFlight :
        /\ pkt.type \in AckPacketTypes
        /\ DeliverPacket(pkt)

DeliverProbeStep ==
    \E pkt \in InFlight :
        /\ pkt.type \in ProbePacketTypes
        /\ DeliverPacket(pkt)

AllPacketTypes == ReqPacketTypes \cup AckPacketTypes \cup ProbePacketTypes
DataReqTypes   == {"HANDOFF", "NEED_PERMIT", "PERMIT", "TOMB", "SETTLE"}

DeliverDataReqPair(i, j) ==
    \E pkt \in InFlight :
        /\ pkt.src = i
        /\ pkt.dst = j
        /\ pkt.type \in DataReqTypes
        /\ DeliverPacket(pkt)

DeliverProbeOrRejoinPair(i, j) ==
    \E pkt \in InFlight :
        /\ pkt.src = i
        /\ pkt.dst = j
        /\ pkt.type \in {"PROBE", "REJOIN_REQ"}
        /\ DeliverPacket(pkt)

DeliverFenceStep ==
    \E pkt \in InFlight :
        /\ pkt.type = "FENCE"
        /\ DeliverPacket(pkt)

DeliverTypePair(t, i, j) ==
    \E pkt \in InFlight :
        /\ pkt.type = t
        /\ pkt.src = i
        /\ pkt.dst = j
        /\ DeliverPacket(pkt)

UnfairClientOrFaultStep ==
    \/ \E m \in CancellableMsgs, r \in Nodes : IssueCancel(m, r)
    \/ \E req \in sink_active : AbortOrphanedExec(req)
    \/ \E pkt \in InFlight : DropPacket(pkt)
    \/ \E pkt \in InFlight : DeliverDuplicate(pkt)
    \/ \E i \in CrashableNodes : CrashNode(i)
    \/ \E i \in CrashableNodes : RebootNode(i)

\* Complete protocol quiescence: zero infinite ownership or permit ping-pong, all wires drained!
QuiescentState ==
    /\ InFlight = {}
    /\ sink_active = {}
    /\ mature_bucket = MaxBucket
    /\ \A m \in Msgs : sink_state[m] \in {"Executed", "Cancelled"}
    /\ \A i \in Nodes :
        alive[i] =>
            /\ ~healing[i]
            /\ ~pending_handoff[i].active
            /\ ~pending_permit[i].active
            /\ gc_watermark[i] = MaxBucket
            /\ durable_chunks[i] = {}
            /\ tombstones[i] = {}

QuiescentStutter ==
    /\ QuiescentState
    /\ UNCHANGED vars

Next ==
    \/ \E i \in ColdRestartNodes, j \in Nodes : SendRecoverySyncReq(i, j)
    \/ NodeForwardAll
    \/ NodeSyncAll
    \/ NodeControlAll
    \/ SinkProgressStep
    \/ DeliverReqStep
    \/ DeliverAckStep
    \/ DeliverProbeStep
    \/ AdvanceBucketClock
    \/ UnfairClientOrFaultStep
    \/ QuiescentStutter

\* Pure Weak Fairness (WF_vars ONLY — zero SF_vars!).
Fairness ==
    /\ \A i \in ColdRestartNodes : \A j \in Nodes \ {i} :
        /\ WF_vars(SendRecoverySyncReq(i, j))
        /\ WF_vars(DeliverTypePair("RECOVERY_SYNC_REQ", i, j))
        /\ WF_vars(DeliverTypePair("RECOVERY_SYNC_SNAP", j, i))
    /\ WF_vars(NodeForwardAll)
    /\ WF_vars(SinkProgressStep)
    /\ WF_vars(DeliverAckStep)
    /\ WF_vars(DeliverFenceStep)
    /\ WF_vars(AdvanceBucketClock)
    /\ \A i \in Nodes : \A j \in Nodes \ {i} :
        /\ WF_vars(NodeSyncStep(i, j))
        /\ WF_vars(NodeControlStep(i, j))
        /\ WF_vars(DeliverDataReqPair(i, j))
        /\ WF_vars(DeliverProbeOrRejoinPair(i, j))
        /\ WF_vars(DeliverTypePair("PROBE_ACK", i, j))

Spec     == Init /\ [][Next]_vars
FairSpec == Spec /\ Fairness

-----------------------------------------------------------------------------
(* Safety Invariants                                                       *)

TypeOK ==
    /\ exec_since_grant \in [Nodes -> 0..PermitYieldQuantum]
    /\ observer_mode \in [Nodes -> BOOLEAN]
    /\ \A i \in Nodes :
        /\ durable_chunks[i] \subseteq Msgs
        /\ tombstones[i] \subseteq Msgs
        /\ settled_msgs[i] \subseteq Msgs
        /\ gc_watermark[i] \in (-1)..MaxBucket
        /\ node_gen[i] \in 0..1
        /\ local_permit[i] \in 0..CMax
        /\ node_inflight[i] \in 0..CMax
        /\ alive[i] \in BOOLEAN
        /\ healing[i] \in BOOLEAN
        /\ fenced_self[i] \in BOOLEAN
        /\ node_epoch[i] \in 0..MaxReboots
        /\ \A m \in Msgs :
            /\ owns[i][m] \in BOOLEAN
            /\ handoff_ver[i][m] \in 0..1
        /\ \A j \in Nodes :
            /\ obs_ready[i][j] \in BOOLEAN
            /\ rx_permit_turn[i][j] \in (-1)..MaxPermitTurn
            /\ last_permit_turn[i][j] \in (-1)..MaxPermitTurn
            /\ permit_sent_seq[i][j] \in 0..MaxPermitSeq
            /\ permit_recv_seq[i][j] \in 0..MaxPermitSeq
            /\ need_sync[i][j] \in 0..2
            /\ fence_sync[i][j] \in 0..2
            /\ \A m \in Msgs :
                /\ settle_sync[i][j][m] \in 0..2
                /\ tomb_sync[i][j][m] \in 0..2
        /\ \A e \in Entities : known_seq[i][e] \in 0..2
    /\ sink_gen \in 0..1
    /\ sink_fenced \in Nodes \cup {0}
    /\ \A m \in Msgs :
        /\ sink_state[m] \in {"Pending", "Executed", "Cancelled"}
        /\ sink_prev_state[m] \in {"Pending", "Executed", "Cancelled"}
        /\ sink_effect_count[m] \in Nat
        /\ raw_dispatch_count[m] \in Nat
    /\ Cardinality(InFlight) <= MaxInFlight
    /\ mature_bucket \in 0..MaxBucket
    /\ drops \in 0..MaxDrops
    /\ dups \in 0..MaxDups
    /\ crashes \in 0..MaxCrashes
    /\ reboots \in 0..MaxReboots

\* Axiom 1: Pigeonhole k-Replica Durability — every unsettled message (sink_state[m] = "Pending")
\* retains at least one live durable replica on local storage across crashes, takeovers, and GC.
UnsettledReplicaDurabilityInv ==
    \A m \in Msgs :
        (sink_state[m] = "Pending") =>
            \E i \in MsgReplicas(m) :
                /\ alive[i]
                /\ m \in durable_chunks[i]

ObserverWriteGuardInv ==
    \A i \in Nodes : observer_mode[i] =>
        /\ node_inflight[i] = 0 /\ local_permit[i] = 0
        /\ ~\E req \in sink_active : req.node = i
        /\ ~pending_handoff[i].active /\ ~pending_permit[i].active

\* Even an empty replica must not certify a bucket containing pending work.
ReplicaGCInv ==
    \A m \in Msgs : sink_state[m] = "Pending" =>
        \A i \in MsgReplicas(m) : gc_watermark[i] < MsgBucket(m)

\* In the two-owner slice, forbid a return transfer before the first dispatch.
PermitPingPongInv ==
    \A i, j \in Nodes :
        (HasLocalReadyWork(i) /\ HasLocalReadyWork(j) /\ (\A m \in Msgs : raw_dispatch_count[m] = 0)) =>
            ~(permit_recv_seq[i][j] > 0 /\ permit_recv_seq[j][i] > 0)

\* Axiom 3A (Zero-Fault Regime): Mass-1 chunk ownership ensures each message is
\* dispatched at most ONCE at the raw execution layer (even before Sink dedup!).
StrictExactlyOnceNoFault ==
    (~EnableFaults) =>
        \A m \in Msgs :
            /\ raw_dispatch_count[m] <= 1
            /\ Cardinality({i \in Nodes : owns[i][m]}) <= 1

\* Axiom 3A (Exact Ownership Conservation including In-Flight Handoffs):
\* Across non-fenced epoch members, active ownership mass + unreceived durable handoff mass
\* never exceeds 1, and equals 1 whenever m is unsettled and epoch members are at sink_gen.
LiveEpochNodes ==
    {i \in Nodes : i /= sink_fenced /\ ~fenced_self[i]}

LiveOwnerMass(m) ==
    Cardinality({i \in LiveEpochNodes : owns[i][m]})

LiveHandoffMass(m) ==
    Cardinality({i \in LiveEpochNodes :
        /\ pending_handoff[i].active
        /\ pending_handoff[i].msg = m
        /\ pending_handoff[i].dst \in LiveEpochNodes
        /\ handoff_ver[pending_handoff[i].dst][m] < pending_handoff[i].ver
        /\ MsgBucket(m) > gc_watermark[pending_handoff[i].dst]
        /\ m \notin settled_msgs[pending_handoff[i].dst]})

StrictOwnershipConservationInv ==
    EnableSafeGC =>
        /\ \A i \in Nodes : \A m \in settled_msgs[i] :
            /\ ~owns[i][m]
            /\ ~(pending_handoff[i].active /\ pending_handoff[i].msg = m)
        /\ \A m \in Msgs :
            /\ LiveOwnerMass(m) + LiveHandoffMass(m) <= 1
            /\ ((sink_state[m] = "Pending" /\ (\A i \in LiveEpochNodes : node_gen[i] = sink_gen))
                => LiveOwnerMass(m) + LiveHandoffMass(m) = 1)

\* Axiom 2: Per-entity causal partial order — message (e, seq) never starts or settles
\* (neither Executed nor Cancelled) while predecessor (e, seq - 1) is still Pending.
CausalOrderInv ==
    \A m, mp \in Msgs :
        (MsgEntity(m) = MsgEntity(mp) /\ MsgSeq(m) = MsgSeq(mp) + 1) =>
            (sink_state[mp] = "Pending" =>
                /\ ~\E req \in sink_active : req.msg = m
                /\ sink_state[m] = "Pending"
                /\ sink_effect_count[m] = 0)

\* Axiom 3B: Conserved Downstream Permit Field — exact generation-scoped permit conservation:
\*   IdleValidGenPermits + InFlightValidGenPermits + ActiveSinkPermits = CMax,
\* guaranteeing concurrent downstream executions NEVER exceed C_max.
ValidGenNodes ==
    {i \in Nodes : node_gen[i] = sink_gen /\ ~fenced_self[i] /\ i /= sink_fenced}

ActiveSinkCountAt(i) ==
    Cardinality({req \in sink_active : req.node = i})

InFlightGenPermit(i) ==
    IF pending_permit[i].active
       /\ pending_permit[i].gen = sink_gen
       /\ (   pending_permit[i].dst \notin ValidGenNodes
           \/ permit_recv_seq[pending_permit[i].dst][i] < pending_permit[i].seq)
    THEN 1
    ELSE 0

SumNodeVal(S, F(_)) ==
    LET SumRec[T \in SUBSET Nodes] ==
            IF T = {} THEN 0
            ELSE LET x == CHOOSE y \in T : TRUE
                 IN  F(x) + SumRec[T \ {x}]
    IN  SumRec[S]

ActiveGenPermitSum ==
    SumNodeVal(ValidGenNodes, LAMBDA i : local_permit[i])

IdleGenPermitSum ==
    SumNodeVal(ValidGenNodes, LAMBDA i : local_permit[i] - ActiveSinkCountAt(i))

InFlightGenPermitSum ==
    SumNodeVal(ValidGenNodes, InFlightGenPermit)

DownstreamBoundInv ==
    /\ Cardinality(sink_active) <= CMax
    /\ (EnablePermitConservation => ActiveGenPermitSum <= CMax)

StrictPermitConservationInv ==
    EnablePermitConservation =>
        /\ \A req \in sink_active :
            /\ req.gen = sink_gen
            /\ req.node \in ValidGenNodes
        /\ \A i \in ValidGenNodes :
            local_permit[i] >= ActiveSinkCountAt(i)
        /\ IdleGenPermitSum + InFlightGenPermitSum + Cardinality(sink_active) = CMax

\* Axiom 3B: Generation-Scoped Permit-Turn Deduplication — within each generation,
\* provider i's demand-turn watermark rx_permit_turn[i][j] never regresses below its
\* last served turn last_permit_turn[i][j], cached demand obs_ready[i][j] is armed ONLY
\* for a strictly newer requester demand turn (preventing duplicate/stale demand packets
\* or same-generation provider crash-reboots from triggering redundant permit transfers),
\* and total permits sent i -> j in the active generation never exceed rx_permit_turn[i][j] + 1.
PermitTurnDedupInv ==
    EnablePermitConservation =>
        \A i, j \in Nodes :
            /\ last_permit_turn[i][j] <= rx_permit_turn[i][j]
            /\ (obs_ready[i][j] => rx_permit_turn[i][j] > last_permit_turn[i][j])
            /\ permit_sent_seq[i][j] <= rx_permit_turn[i][j] + 1

\* Axiom 4: Causally-prior cancellation completely suppresses downstream execution dispatch.
ZeroFaultCancelSuppressionInv ==
    \A m \in Msgs :
        cancelled_pre_mature[m] =>
            /\ raw_dispatch_count[m] = 0
            /\ sink_state[m] /= "Executed"
            /\ sink_effect_count[m] = 0

\* Axiom 3A + 4: Sink Active-Pending & Per-Message Admission Exclusivity — every in-flight
\* execution admitted into sink_active corresponds to a still-Pending message with at most
\* one active execution entry per message (already-Executed or Cancelled terminal messages
\* are never re-admitted into sink_active).
SinkActivePendingInv ==
    /\ \A req \in sink_active : sink_state[req.msg] = "Pending"
    /\ \A m \in Msgs : Cardinality({req \in sink_active : req.msg = m}) <= 1

\* Axiom 3A + 4: Mutually Exclusive Terminal Arbitration at Linearizable Sink
\* (Pending -> Executed OR Pending -> Cancelled; terminal states are absorbing fixed points;
\* downstream side-effect executes <= 1 time).
MonotoneSinkExactlyOnceInv ==
    \A m \in Msgs :
        /\ sink_effect_count[m] <= 1
        /\ (sink_state[m] = "Executed" <=> sink_effect_count[m] = 1)

MonotoneSinkLatticeInv ==
    /\ MonotoneSinkExactlyOnceInv
    /\ \A m \in Msgs :
        /\ (sink_prev_state[m] = "Executed" => sink_state[m] = "Executed")
        /\ (sink_prev_state[m] = "Cancelled" => sink_state[m] = "Cancelled")

\* Axiom 4: Safe Whole-Bucket GC — once bucket b <= gc_watermark[i] has been physically
\* unlinked on node i, no message or tombstone from bucket b is ever re-admitted or executed!
NoZombieResurrectionInv ==
    \A i \in Nodes, m \in Msgs :
        (gc_watermark[i] >= MsgBucket(m)) =>
            /\ m \notin durable_chunks[i]
            /\ m \notin tombstones[i]
            /\ m \notin settled_msgs[i]
            /\ ~owns[i][m]
            /\ ~IsExecutingAtNode(i, m)

-----------------------------------------------------------------------------
(* Temporal Liveness Properties (Checked under Pure WF_vars FairSpec)      *)

\* Every published message eventually settles at the Sink (uncancelled messages as "Executed").
AllTasksEventuallySettled ==
    <>(\A m \in Msgs :
        /\ sink_state[m] \in {"Executed", "Cancelled"}
        /\ (~cancel_issued[m] => sink_state[m] = "Executed"))

EventualSettlement == AllTasksEventuallySettled

\* Every bucket 0..MaxBucket eventually reaches gc_watermark on all live nodes with empty buckets.
EventualBucketGC ==
    <>(\A i \in Nodes :
        alive[i] =>
            /\ gc_watermark[i] = MaxBucket
            /\ durable_chunks[i] = {}
            /\ tombstones[i] = {}
            /\ settled_msgs[i] = {})

EventualQuiescence ==
    <>[]QuiescentState

=============================================================================
