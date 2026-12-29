"""independent projection ObserverRecoverySync: m1 owned by A,
replicated at A,B. Only B may crash or be fenced once. C is non-replica.
A holds the only permit and needs B only after settling m1. As a result
no NEED/HANDOFF, no probes distinct from retransmit, no transfer.
B lifecycle h: original, dead, observing, healing, healed. A's phase a:
ready, running, settled. B's b: absent, unsettled, settled.
x = A fenced B, z = C learned B fenced, y = B learned B fenced.
sa/sb/fs represent the two SETTLE and one FENCE obligation states.
Guard disjunctions are counted by branch, even for equal successors.
As read here the existential at TLA+ lines 1156-1163 includes the GC test.
S/K denote settlement and acknowledgement, Q/R recovery request and
snapshot, F/G fence and acknowledgement, J/I rejoin request and reply.
"""
from collections import Counter, namedtuple, deque
State = namedtuple('State', 'a b g h k x y z sa sb fs probe rec w')

def successors(s, guard):
    a, b, g, h, k, x, y, z, sa, sb, fs, probe, rec, w = s
    al = h in (0, 4)
    n = len(w)
    done = a == 2
    ga = g & 1
    gb = g & 2
    gc = g & 4
    if a == 0:
        yield ('start', s._replace(a=1))
    if a == 1:
        yield ('finish', s._replace(a=2, sa=0))
    if done and (not ga):
        for condition in (x, sa == 2):
            if condition:
                yield ('a-gc', s._replace(g=g | 1, sa=2))
    if al and (not gb) and (b != 1):
        for condition in (y, sb == 2) if b else (True,):
            if condition:
                yield ('b-gc', s._replace(g=g | 2, b=0, sb=2))
    if not gc:
        yield ('c-gc', s._replace(g=g | 4))
    if probe and (not x) and done and (not ga) and (sa != 2):
        yield ('fence', s._replace(x=1, probe=0, fs=0))
    if done and (not ga) and (not x) and (sa != 2) and (n < 2):
        yield ('settle-a', s._replace(sa=1, probe=sa == 1, w=w | {('S', 1)}))
    if al and (not gb) and (not y) and (b == 2) and (sb != 2) and (n < 2):
        yield ('settle-b', s._replace(sb=1, w=w | {('S', 2)}))
    if x and fs != 2 and (n < 3):
        yield ('send-fence', s._replace(fs=1, w=w | {('F',)}))
    if h == 0:
        yield ('crash', s._replace(h=1, sb=0 if b == 2 and (not y) else 2))
    if h == 1:
        for condition in (True, x):
            if condition:
                yield ('restart', s._replace(h=2 if guard else 3, b=0))
    if h == 3:
        bn = 2 if b and done else b
        yield ('heal', s._replace(h=4, k=k or done, y=x, b=bn, sb=0 if not x and bn == 2 else 2, rec=0))
    if h == 2 and n < 3:
        for j in (1, 3):
            if not rec & 1 << j:
                yield ('pull', s._replace(w=w | {('Q', j)}))
    if al and n == 0:
        for j in (1, 3):
            if b:
                choices = (b == 1 and j == 1,) if y else (b == 1 and j == 1, not gb)
                for condition in choices:
                    if condition:
                        yield ('rejoin', s._replace(w=w | {('J', j, y, b == 1)}))
    for p in w:
        t = p[0]
        v = w - {p}
        if t == 'R' and h != 2 or ((t == 'I' or p in [('S', 1), ('K', 2)]) and h in (1, 2)):
            yield ('ignore', s._replace(w=v))
        elif t == 'Q':
            _, j = p
            snap = ('R', j, x if j == 1 else z, bool(ga if j == 1 else gc), done if j == 1 else z)
            yield ('snapshot', s._replace(w=v | {snap}))
        elif t == 'R':
            _, j, ng, wm, know = p
            bn = 1 if j == 1 and (not wm) and (not gb) else b
            yield ('apply%d' % j, s._replace(w=v, h=3 if bn or done else 2, b=bn, k=k or done or know, y=x, rec=rec | 1 << j))
        elif t == 'F':
            yield ('recv-fence', s._replace(z=1, w=v | {('G',)}))
        elif t == 'G':
            yield ('ack-fence', s._replace(fs=2, w=v))
        elif t == 'J':
            _, j, fenced, unsettled = p
            if (x if j == 1 else z) and (not fenced or (unsettled and j == 1 and done)):
                v = v | {('I', j, bool(ga if j == 1 else gc))}
            yield ('recv-rejoin', s._replace(w=v))
        elif t == 'I':
            _, j, wm = p
            yield ('sync', s._replace(w=v, y=1, k=1, rec=0, sb=2, b=2 if j == 1 and b else b))
        elif t == 'S':
            if p[1] == 1:
                yield ('recv-settle-a', s._replace(k=1, b=2 if b else 0, w=v | {('K', 1)}))
            elif x:
                yield ('recv-settle-fenced', s._replace(w=v | {('I', 1, bool(ga))}))
            else:
                yield ('recv-settle-b', s._replace(w=v | {('K', 2)}))
        elif t == 'K':
            if p[1] == 1:
                yield ('ack-settle-a', s._replace(w=v, sa=2 if sa == 1 else sa, probe=0 if sa == 1 else probe))
            else:
                yield ('ack-settle-b', s._replace(w=v, sb=2 if sb == 1 else sb))
        else:
            raise AssertionError(p)
    if not w and done and ga and gc and (h == 1 or (al and gb)):
        yield ('stutter', s)

def run(guard):
    initial = State(0, 1, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, frozenset())
    queue = deque([(initial, 1)])
    seen = {initial}
    counts = Counter()
    examples = {}
    generated = 1
    bad = None
    while queue:
        s, d = queue.popleft()
        any_child = False
        for a, u in successors(s, guard):
            generated += 1
            any_child = True
            if a in ['apply1', 'apply3']:
                category = (a, 'complete' if u.h == 3 else 'incomplete', 'fenced' if u.x else 'unfenced', 'pending' if u.a != 2 else 'settled')
                counts[category] += 1
                examples.setdefault(category, d + 1)
            if u.a != 2 and u.g & 3:
                bad = d + 1
                break
            if u not in seen:
                seen.add(u)
                queue.append((u, d + 1))
        assert any_child
        if bad:
            break
    return ((generated, len(seen), d), counts, bad)
