"""cross-check on reduced models under the listed weak fairness groups.
In a finite graph, a reachable SCC can have a fair run visiting all its states
iff each continuously enabled fair action on that SCC has an internal edge.
A failed test for an SCC also excludes all its sub-SCCs. Every state has the
implicit TLA stutter. In the permit slice each nonstuttering action is
weakly fair within some group. A single union suffices on the acyclic
nonstuttering graph. The absence of nontrivial SCCs is checked below. Group enablement only counts non-stuttering transitions.
"""
from collections import defaultdict

def scc(g):
    seq = {}
    low = {}
    stack = []
    active = set()

    def visit(i):
        seq[i] = len(seq)
        low[i] = seq[i]
        stack.append(i)
        active.add(i)
        for j in g[i]:
            if j not in seq:
                yield from visit(j)
                low[i] = min(low[i], low[j])
            elif j in active:
                low[i] = min(low[i], seq[j])
        if low[i] == seq[i]:
            sc = set()
            while True:
                j = stack.pop()
                active.remove(j)
                sc.add(j)
                if j == i:
                    break
            yield sc
    for i in g:
        if i not in seq:
            yield from visit(i)
import observer as o
import slice as p
from collections import Counter

def analyze(initial, successors, labels, terminal):
    nodes = [initial]
    index = {initial: 0}
    G = defaultdict(dict)
    keys = {}
    for i, s in enumerate(nodes):
        G[i]
        for action, u in successors(s):
            if s == u:
                continue
            if u not in index:
                index[u] = len(nodes)
                nodes.append(u)
            j = index[u]
            bitmask = 0
            for key in labels(s, action, u):
                bitmask |= 1 << keys.setdefault(key, len(keys))
            G[i].setdefault(j, {'mask': 0})
            G[i][j]['mask'] |= bitmask
    stats = Counter()
    for sc in scc(G):
        stats['scc'] += 1
        if len(sc) > 1:
            stats['multi'] += 1
        if all((terminal(nodes[i]) for i in sc)):
            stats['terminal'] += 1
            continue
        common = -1
        taken = 0
        for i in sc:
            mask = 0
            for j, attrs in G[i].items():
                mask |= attrs['mask']
                if j in sc:
                    taken |= attrs['mask']
            common &= mask
        if not common & ~taken:
            stats['fair-nonterminal'] += 1
    return stats

def observer_labels(s, a, u):
    if a in ('start', 'heal', 'a-gc', 'b-gc', 'c-gc', 'fence'):
        return ['forward']
    if a == 'finish':
        return ['finish']
    if a in ('crash', 'restart'):
        return []
    if a in ('settle-a', 'settle-b', 'send-fence'):
        return ['sync-' + a]
    if a in ('pull', 'rejoin'):
        packet, = u.w - s.w
        return [(a, packet[1])]
    packet, = s.w - u.w
    t = packet[0]
    if t == 'F':
        return ['fence-delivery']
    if t in ['K', 'I', 'G']:
        return ['ack']
    if t == 'R':
        return ['ack', ('snapshot-delivery', packet[1])]
    assert t in ('J', 'Q', 'S')
    return [packet[:2]]

def check():
    initial = o.State(0, 1, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, frozenset())
    stats = analyze(initial, lambda s: o.successors(s, True), observer_labels, lambda s: not s.w and s.a == 2 and (s.g & 5 == 5) and (s.h == 1 or (s.h in (0, 4) and s.g & 2)))
    assert stats['terminal'] and stats['fair-nonterminal'] == 0
    print('Q3 observer projection has no reachable fair nonquiescent component')
    initial = p.S((0, 0), 0, p.Z, p.Z, p.M, p.M, p.Z, p.Z, frozenset(), (0, 0, 0))
    for start, h in [((0, 0, 2), True), ((1, 0, 0), True), ((1, 0, 0), False)]:
        stats = analyze(initial, lambda s: p.next_states(s, start, h, True), lambda s, a, u: ['nonstutter'], lambda s: s.gc == 7 and (not s.wire))
        assert stats['multi'] == 0
        fair_bad = bool(stats['fair-nonterminal'])
        assert fair_bad != h
        print(f'Q2 CMax={sum(start)} hysteresis={h} fair nonquiescent component={fair_bad}')
