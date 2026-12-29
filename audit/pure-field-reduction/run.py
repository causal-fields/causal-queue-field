"""Small, deterministic algebra checks. No network, persistence or TLC run."""

from itertools import product


def require(condition, context):
    if not condition:
        raise AssertionError(context)


def check_flux():
    # A unit is either held at the source, in transit, or held at the receiver.
    # A delivery without its ACK leaves the sender's observable tuple unchanged.
    initial = 1
    sent = 1
    before_ack = set()
    residuals = set()
    for received in (0, 1):
        held_source = initial - sent
        held_dest = received
        in_transit = sent - received
        require(held_source + held_dest + in_transit == initial, received)
        before_ack.add((held_source, sent, "unconfirmed"))
        residuals.add(in_transit)
    require(len(before_ack) == 1 and residuals == {0, 1}, "ambiguous ACK")
    print("flux: same sender observation, possible undelivered amounts = 0 or 1")

    # Hypothetical extension with two outstanding sends. Each number is
    # a certified cumulative total on one edge within one generation.
    high = credited = unit_rule = 0
    for total in (2, 1, 2):
        delta = max(0, total - high)
        credited += delta
        unit_rule += int(total > high)
        high = max(high, total)
    require((credited, unit_rule) == (2, 1), "out-of-order cumulative update")
    print(f"out-of-order totals: positive delta = {credited}, unit increment = {unit_rule}")


def prefix(closed):
    end = 0
    while end + 1 in closed:
        end += 1
    return end


def check_retirement():
    # Replaying an old carrier for branch 2 must distinguish these histories.
    sparse = {1, 3}
    complete = {1, 2, 3}
    require(max(sparse) == max(complete), "negative control needs equal maxima")
    require(prefix(sparse) < 2 <= prefix(complete), "branch 2 still open")
    require(prefix(sparse | {2}) == prefix(complete), "filling a hole")
    print("retirement: equal maxima, branch 2 still open in only one history")

    # Same logical request after a lost acknowledgement and a branch change.
    attempts = [(1, "r"), (2, "r")]
    local_keys = set(attempts)
    original_keys = {request for _, request in attempts}
    require((len(local_keys), len(original_keys)) == (2, 1), "cross-branch retry")
    print("retry: distinct branch-local keys = 2, original request identities = 1")


def join(left, right):
    result = dict(left)
    for bucket, version in right.items():
        result[bucket] = max(result.get(bucket, version), version)
    return result


def project(facts, watermark):
    return {b: v for b, v in facts.items() if b > watermark}


def one_winner(facts):
    if not facts:
        return {}
    bucket = max(facts, key=lambda b: (facts[b], b))
    return {bucket: facts[bucket]}


def check_projection():
    # One entity, one coalescing key. The maps store witnesses per bucket.
    samples = [
        {b: v for b, v in zip((10, 11), versions) if v is not None}
        for versions in product((None, 2, 9), repeat=2)
    ]
    for x, y, w in product(samples, samples, (9, 10, 11)):
        after = project(join(x, y), w)
        before = join(project(x, w), project(y, w))
        require(after == before, (x, y, w))

    facts = {10: 9, 11: 2}
    lost = project(one_winner(facts), 10)
    kept = one_winner(project(facts, 10))
    require(lost == {} and kept == {11: 2}, "cross-bucket max")
    print(f"witness: one global winner then prune = {lost}, prune then select = {kept}")


def next_visible(n, owner, mask):
    """Only the current owner and its local visibility mask guide selection."""
    for advance in range(1, n):
        candidate = (owner + advance) % n
        if mask & (1 << candidate):
            return candidate
    raise ValueError("no visible demand")


def check_ring():
    passed = 0
    expected = sum(n * (n - 1) * 2 ** (n - 2) for n in range(2, 9))
    for n in range(2, 9):
        for owner, target in product(range(n), repeat=2):
            if owner == target:
                continue
            for mask in range(1 << n):
                if mask & (1 << owner) or not mask & (1 << target):
                    continue
                peer = next_visible(n, owner, mask)
                old = (target - owner) % n
                new = (target - peer) % n
                require(new < old, (n, owner, target, mask, peer))
                passed += 1
    require(passed == expected, "incomplete enumeration")
    print(f"rank: strict decrease for {passed}/{expected} input tuples")

    # Changing only the choice rule can skip a continuously visible target.
    demand = (2, 1, 2)
    n, target, owner = len(demand), 1, 0
    path = [owner]
    for _ in range(2):
        eligible = [i for i in range(n) if i != owner and demand[i] > 0]
        owner = max(eligible, key=demand.__getitem__)
        path.append(owner)
    require(path == [0, 2, 0] and target not in path, path)
    print(f"largest demand first: owners {path}, visible target {target} skipped")

    # Changing only the visibility assumption permits a jump past the target.
    peer = next_visible(3, 0, 1 << 2)
    old, new = (target - 0) % 3, (target - peer) % 3
    require(new > old, "missing target")
    print(f"hidden target: remaining distance grows from {old} to {new}")


if __name__ == "__main__":
    check_flux()
    check_retirement()
    check_projection()
    check_ring()
    print("PASS")
