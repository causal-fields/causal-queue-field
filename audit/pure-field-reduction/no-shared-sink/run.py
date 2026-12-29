"""只枚举固定权利集上的双副本观测。无网络、执行器或 TLC 调用。"""

from itertools import product

N = 6
COMPATIBLE = ("..", "a.", ".a", "aa", "v.", ".v", "vv")


def decide(view, *, require_release=True):
    if "v" in view:
        return "V"
    if require_release and "." in view:
        return "?"
    return "A"


def check(condition):
    if not condition:
        raise ValueError("枚举结果与独立推导不一致")


def check_completions():
    # 用完整输入的结果构造各个部分观察允许的结果集。
    possible = {}
    for full in product("av", repeat=N):
        verdict = "A" if all(s == "a" for s in full) else "V"
        for visible in product((False, True), repeat=N):
            view = "".join(s if keep else "." for s, keep in zip(full, visible))
            possible.setdefault(view, set()).add(verdict)
    check(len(possible) == 3**N)
    expected = {"A": {"A"}, "V": {"V"}, "?": {"A", "V"}}
    for view, outcomes in possible.items():
        check(outcomes == expected[decide(view)])
    print(f"local_views={len(possible)} completion_check=ok")


def enumerate_pairs(label, *, require_release=True, forbid_fork=True):
    alphabet = COMPATIBLE if forbid_fork else COMPATIBLE + ("av", "va")
    total = overlap = opposed = both_a = 0
    for columns in product(alphabet, repeat=N):
        left, right = zip(*columns)
        x = decide(left, require_release=require_release)
        y = decide(right, require_release=require_release)
        total += 1
        if x != "?" and y != "?":
            overlap += 1
            opposed += (x != y)
            both_a += (x == y == "A")
    print(f"{label} inputs={total} overlap={overlap} opposed={opposed} both_A={both_a}")
    return total, overlap, opposed, both_a


def show(label, left, right, *, require_release=True, forbid_fork=True):
    check(len(left) == len(right) == N)
    check(all(x + y in COMPATIBLE for x, y in zip(left, right)) == forbid_fork)
    x = decide(left, require_release=require_release)
    y = decide(right, require_release=require_release)
    print(f"{label} {left}/{right} -> {x}/{y}")
    return x, y


def separate_traces():
    print("separate_traces (outside six-right enumeration)")
    # A 把未决权转给 B，此后 A 无权选择，B 仍可撤销。
    holder = {"r": "A"}
    released = set()
    check(holder["r"] == "A")
    holder["r"] = "B"
    local = decide("a" if "r" in released else ".")
    mistaken = decide("a" if holder["r"] != "A" else ".")
    check("r" not in released and holder.pop("r") == "B")
    remote = decide("v")
    check((local, mistaken, remote) == ("?", "A", "V"))
    print(f"transfer r:A->B local_A={local} transfer_as_release={mistaken} B_uses_r={remote}")

    # 两份权中只有 r 释放，重复送达不覆盖 s。
    rights = ("r", "s")
    receipts = ("r", "r")
    local = decide(["a" if key in receipts else "." for key in rights])
    mistaken = "A" if len(receipts) == len(rights) else "?"
    final = decide(["a" if key in receipts else "v" for key in rights])
    check((local, mistaken, final) == ("?", "A", "V"))
    print(f"duplicates rights=r,s releases=r,r by_id={local} by_count={mistaken} after_s_veto={final}")


def main():
    print(f"rights={N} replicas=2")
    check_completions()
    good = enumerate_pairs("baseline")
    silence = enumerate_pairs("silence", require_release=False)
    fork = enumerate_pairs("fork", forbid_fork=False)
    check(good == (7**N, 7**N - 2 * 5**N + 4**N + 1, 0, 1))
    check(silence == (7**N, 7**N, 2 * (5**N - 4**N), 4**N))
    check(fork == (9**N, (3**N - 2**N + 1)**2, 2 * (3**N - 2**N), 1))

    suffix = "a" * (N - 1)
    used, unseen, released = (s + suffix for s in "v.a")
    check(show("delayed", used, unseen) == ("V", "?"))
    check(show("silence", used, unseen, require_release=False) == ("V", "A"))
    check(show("delivered", used, used, require_release=False) == ("V", "V"))
    check(show("fork", used, released, forbid_fork=False) == ("V", "A"))
    check(show("dual_eligibility", released, released) == ("A", "A"))
    separate_traces()


if __name__ == "__main__":
    main()
