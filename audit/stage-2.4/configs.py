"""Check the reference files and the internal consistency of recorded runs."""
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
SPEC = "210c1ee1a9eb3826c33c923d8c7e39ed9b8c28db4100f1fbf6f421558b24b7cc"
CFGS = "892f104d4b627634e0fb288bf226e9820385a22981f467df23c9f7c92c3dfc1c"


def normalized(path):
    return path.read_bytes().replace(b"\r\n", b"\n")


def check():
    formal = ROOT / "formal"
    assert hashlib.sha256(normalized(formal / "CausalQueueField.tla")).hexdigest() == SPEC
    files = sorted(formal.glob("*.cfg"))
    encoded = b"".join(p.name.encode() + b"\0" + normalized(p) for p in files)
    assert hashlib.sha256(encoded).hexdigest() == CFGS, "Configuration baseline changed"
    print("Q1 specification and configuration digests match 89a4663")
    cfgs = {}
    for path in files:
        text = normalized(path).decode()
        tokens = " ".join(line.split(r"\*", 1)[0] for line in text.splitlines()).split()
        assert tokens[:2] == ["SPECIFICATION", "FairSpec"]
        assert not set(tokens).intersection({"CONSTRAINT", "ACTION_CONSTRAINT", "SF_vars"})
        cfgs[path.stem.removeprefix("CausalQueueField_")] = tokens
    assert len(cfgs) == 22
    negs = sorted(n for n in cfgs if n.startswith("Neg_"))
    assert len(negs) == 9
    switches = set()
    for neg in negs:
        target = cfgs[neg]
        pairs = []
        for name, baseline in cfgs.items():
            if name in negs or len(target) != len(baseline):
                continue
            changed = [i for i, t in enumerate(target) if t != baseline[i]]
            if len(changed) != 1:
                continue
            i = changed[0]
            if target[i] == "FALSE" and baseline[i] == "TRUE" and target[i-1] == "=":
                pairs.append((name, target[i-2]))
        assert len(pairs) == 1, neg
        positive, switch = pairs[0]
        assert switch.startswith("Enable") and switch not in switches
        switches.add(switch)
        print(f"{neg} <- {positive} ({switch})")

    log = (ROOT / "results/tlc_verification.txt").read_text(encoding="utf-8")
    assert "SHA-256 specification: " + SPEC in log
    head, *parts = re.split(r"^==== RUN (.*?) ====\s*$", log, flags=re.M)
    blocks = dict(zip(parts[::2], parts[1::2]))
    assert len(blocks) == len(parts) // 2 == 29
    assert {k for k in blocks if not k.startswith("Supplement ")} == set(cfgs) | {"SANY2"}
    totals = {}
    for name, body in blocks.items():
        line, = [s for s in head.splitlines() if s.startswith(name + " | ")]
        rc = int(re.search(r"ExitCode: (\d+)", body)[1])
        assert int(re.search(r"exit=(\d+)", line)[1]) == rc, name
        if name == "SANY2":
            assert rc == 0 and "Linting of module CausalQueueField" in body
            continue
        if name.startswith("Supplement "):
            outcome, counts = re.split(r" (?=\d+ states generated,)", line.split(" | ")[2])
            split = counts.index(" The depth")
            assert all(x in body for x in [outcome, counts[:split], counts[split+1:]])
            continue
        assert f"formal/CausalQueueField_{name}.cfg" in body
        if "Sim" in name:
            sample = re.findall(r"(\d+) states checked, (\d+) traces generated \(trace length: mean=(\d+)", body)
            checked, traces, mean = sample[-1]
            assert rc == 0 and "-depth 100" in body
            assert f"checked={checked} | traces={traces} | depth<=100 | mean={mean}" in line
            continue
        counts = re.search(r"^(\d+) states generated, (\d+) distinct states found, (\d+) states left", body, re.M)
        generated, distinct, left = map(int, counts.groups())
        depth = int(re.search(r"The depth of the complete state graph search is (\d+)", body)[1])
        assert f"generated={generated} | distinct={distinct} | depth={depth}" in line
        if name in negs:
            assert rc == (11 if name == "Neg_NoTakeover" else 12)
            assert "Error: " + line.rsplit(" | ", 1)[1] in body
        else:
            assert rc == left == 0
            assert "Checking 3 branches of temporal properties for the complete state space" in body
            totals[name] = (generated, distinct, depth)
    assert len(totals) == 10
    print("Q1 recorded summary matches 23 main and 6 supplementary run blocks")
    return totals
