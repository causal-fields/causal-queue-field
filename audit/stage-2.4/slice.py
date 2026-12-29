"""Independent finite enumeration for the zero-fault {1,4} permit slice.
This is a cross-check of a hand projection. It is not a TLA interpreter.
Nodes 1,2,3 are indexed 0,1,2. Each owner has one task; the next node
is its only other replica. Msg 1,4 have distinct entities and no predecessors.
No handoff is enabled because the backlog gap is at most 1. Each task's
phase encodes ready, executing, finished, SETTLE sent, SETTLE delivered,
or SETTLE_ACK delivered, in that order. GC is kept separately.
"""
from collections import namedtuple, Counter, deque
S = namedtuple('S', 'phase gc sent recv seen last obs need wire q')
N = range(3)
Z = (0,) * 9
M = (-1,) * 9

def assign(seq, k, val):
    return seq[:k] + (val,) + seq[k + 1:]

def reset(seq, k):
    return seq[:3 * k] + (0,) * 3 + seq[3 * k + 3:]

def turn(s, i):
    return sum(s.sent[3 * i:3 * i + 3]) + sum(s.recv[3 * i:3 * i + 3])

def next_states(s, p0, hysteresis, quantum):
    f = s.phase
    p = [p0[i] - sum(s.sent[3 * i:3 * i + 3]) + sum(s.recv[3 * i:3 * i + 3]) for i in N]
    assert min(p) >= 0 and sum(p) + sum((t[0] == 'P' for t in s.wire)) == sum(p0)
    active = [i < 2 and f[i] == 1 for i in N]
    ready = [i < 2 and f[i] == 0 for i in N]
    assert all((p[i] >= active[i] for i in N))
    pending = [-1] * 3
    for t, i, j, *_ in s.wire:
        if t == 'P':
            pending[i] = j
        if t == 'A':
            pending[j] = i
    n = len(s.wire) + sum((a in (3, 4) for a in f))
    assert n <= 3
    for i in (0, 1):
        a = f[i]
        if a == 0 and p[i] or (a == 2 and n < 2) or a in (1, 3, 4):
            q = assign(s.q, i, int(quantum)) if a == 1 else s.q
            yield (('start', 'finish', 'send-settle', 'recv-settle', 'ack-settle')[a], s._replace(phase=assign(f, i, a + 1), q=q))
    for i in N:
        if not s.gc >> i & 1 and (i == 2 or f[i] == 5) and (i == 0 or f[i - 1] >= 4):
            yield ('gc', s._replace(gc=s.gc | 1 << i))
        for j in N:
            if i == j:
                continue
            k = i * 3 + j
            if ready[i] and (not p[i]) and (pending[i] != j) and (not s.need[k]) and (n < 2):
                pkt = ('N', i, j, turn(s, i), s.sent[k])
                yield ('need', s._replace(need=assign(s.need, k, 1), wire=s.wire | {pkt}))
            if p[i] > active[i] and pending[i] == -1 and s.obs[k] and (s.sent[k] < 2) and (n < 3):
                surplus = p[i] > ready[i]
                if not hysteresis or surplus or (quantum and s.q[i]):
                    pkt = ('P', i, j, s.sent[k] + 1)
                    u = s._replace(sent=assign(s.sent, k, s.sent[k] + 1), last=assign(s.last, k, s.seen[k]), obs=assign(s.obs, k, 0), need=reset(s.need, i), wire=s.wire | {pkt})
                    if not hysteresis:
                        yield ('unprotected', u)
                    else:
                        if surplus:
                            yield ('surplus', u)
                        if quantum and s.q[i]:
                            yield ('quantum-overlap' if surplus else 'quantum-only', u)
    for pkt in s.wire:
        t, i, j, r, *z = pkt
        w = s.wire - {pkt}
        k = j * 3 + i
        if t == 'N':
            if z[0] >= s.recv[k] and r >= s.seen[k]:
                w = w | {('D', j, i, r)}
                if r > s.seen[k]:
                    yield ('recv-need', s._replace(wire=w, obs=assign(s.obs, k, 1), seen=assign(s.seen, k, r)))
                    continue
            yield ('other-need', s._replace(wire=w))
        elif t == 'D':
            need = assign(s.need, k, 2) if turn(s, j) == r and s.need[k] == 1 else s.need
            yield ('ack-need', s._replace(wire=w, need=need))
        elif t == 'P':
            assert r == s.recv[k] + 1
            yield ('recv-permit', s._replace(wire=w | {('A', j, i, turn(s, j) + 1)}, recv=assign(s.recv, k, r), q=assign(s.q, j, 0), obs=assign(s.obs, k, 0), need=reset(s.need, j)))
        elif t == 'A':
            obs = assign(s.obs, k, 0) if r > s.seen[k] else s.obs
            yield ('ack-permit', s._replace(wire=w, obs=obs))
    if s.gc == 7 and (not s.wire):
        yield ('stutter', s)

def run(p0, hysteresis=True, quantum=True, stop=False):
    s0 = S((0, 0), 0, Z, Z, M, M, Z, Z, frozenset(), (0, 0, 0))
    queue = deque([(s0, 1)])
    seen = {s0}
    counts = Counter()
    dead = None
    ping = None
    depth = 1
    while queue:
        s, d = queue.popleft()
        depth = max(depth, d)
        any_child = False
        for a, u in next_states(s, p0, hysteresis, quantum):
            any_child = True
            counts[a] += 1
            if u.phase == (0, 0) and u.recv[1] and u.recv[3] and (ping is None):
                ping = d + 1
            if u not in seen:
                seen.add(u)
                queue.append((u, d + 1))
        if not any_child and dead is None:
            dead = d
        if stop and ping is not None:
            break
    return ((sum(counts.values()) + 1, len(seen), depth), counts, dead, ping)
