"""Recheck the pinned evidence, two manual projections and their controls."""
import sys

if not __debug__:
    raise RuntimeError("Use Python without optimization, assertions are required.")
sys.dont_write_bytecode = True

import configs
import observer
import slice as permits
import weak_fair


def check():
    print("Manual finite projections only. No SANY or TLC execution.")
    records = configs.check()
    for initial in [(0, 0, 2), (1, 0, 0)]:
        stats, branches, dead, ping = permits.run(initial)
        if sum(initial) == 2:
            assert stats == records["PermitSurplusHysteresis"]
        assert dead is None and ping is None
        assert branches["quantum-only"] == 0 and branches["quantum-overlap"] > 0
        print(f"Q2 CMax={sum(initial)} transfer branch hits "
              f"surplus={branches['surplus']} overlap={branches['quantum-overlap']} quantum-only=0")
        _, no_q, dead, ping = permits.run(initial, quantum=False)
        assert no_q["quantum-only"] == no_q["quantum-overlap"] == 0
        assert dead is None and ping is None
        _, _, _, ping = permits.run(initial, hysteresis=False, stop=True)
        assert ping is not None
    _, _, dead, _ = permits.run((1, 0, 0), hysteresis=False)
    assert dead is not None
    print("Q2 disabled hysteresis admits a return before dispatch and a one-permit deadlock")
    stats, decisions, violation = observer.run(True)
    assert violation is None and stats == records["ObserverRecoverySync"]
    assert decisions["apply1", "complete", "unfenced", "pending"] > 0
    assert decisions["apply3", "incomplete", "unfenced", "pending"] > 0
    assert decisions["apply3", "complete", "unfenced", "pending"] == 0
    assert observer.run(False)[2] is not None
    print("Q3 pending task, unfenced: replica suffices, empty reply does not. Guard off: premature GC")
    print("Q2/Q3 both main positive projections match recorded BFS statistics")
    weak_fair.check()
    print("PASS")


if __name__ == "__main__":
    check()
