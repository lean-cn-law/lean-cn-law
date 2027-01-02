"""Check a bounded manual reading against the frozen generic Lean comparator.
Only input fields are sent to Lean. The law and identity mapping are external."""

import collections
import hashlib
import json
import os
import subprocess as sp
import tempfile
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")
root = Path(__file__).resolve().parent


def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()


def load(n):
    return json.loads((root / n).read_bytes())


def put(f, b):
    if f.exists():
        assert b == f.read_bytes(), f
    else:
        f.write_bytes(b)


def check():
    first = load("inputs/challenge-lock.json")
    assert (
        sha(root / "inputs/challenge-lock.json")
        == "ecb5006b597c5917f287a8d12377c030e112f2cc7a3a27eb35a783e0027b4792"
    )
    for k, h in first["sha256"].items():
        if k not in ("engineering-check.json", "engineering/evidence/handoff.json"):
            assert sha(root / k) == h, k
    receipt = load("inputs/receipt.json")
    assert first["sha256"]["engineering-check.json"] == receipt["original_crosscheck_sha256"]
    assert (
        first["sha256"]["engineering/evidence/handoff.json"] == receipt["original_handoff_sha256"]
    )
    sel = load("inputs/challenge-selection.json")
    assert (
        sha(root / "inputs/challenge-selection.json")
        == "e546b6f1422595677bdab560f1b11c2ebc47454ecbcc017fcbdf6e56f4aca412"
    )
    assert (
        sel["cases"] == [1, 2, 3]
        and sel["first"] == sel["headings"][0][1] == load("inputs/sources.json")["labor"][1]
    )
    src = load("inputs/sources.json")
    assert sel["lock"] == sha(root / "inputs/challenge-lock.json")
    reg = load("inputs/cases.json")
    ids = set()
    control = []
    calls = []
    expect = []
    decode = {"noHearing": None, "missing": None, "allowed": True, "denied": False}
    for v in reg["rows"]:
        k, refs, target, x, y, s, g, note = v
        assert all(t in src for t in refs.split(",")) and target and note and k not in ids
        ids.add(k)
        assert type(s) is bool
        a, b = decode[x], decode[y]
        p = "incomparable" if not s or a is None or b is None else "changed" if a != b else "same"
        assert p == g, (k, g, p)
        calls.append((s, x, y))
        expect.append(g)
        control.append([k, g])
    # Negative and boundary cases: the full abstract input product.
    for s in [False, True]:
        for x, a in decode.items():
            for y, b in decode.items():
                calls.append((s, x, y))
                expect.append(
                    "incomparable"
                    if not s or a is None or b is None
                    else "changed"
                    if a != b
                    else "same"
                )
    test = "import Hearing\n" + "".join(
        "#eval Hearing.compare " + str(s).lower() + " ." + x + " ." + y + "\n"
        for s, x, y in calls
    )
    runtime = root
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "RunCodes.lean"
        path.write_text(test, encoding="utf8")
        output = sp.check_output(
            ["lean", str(path)],
            cwd=runtime,
            env=dict(os.environ, LEAN_PATH=str(runtime)),
            timeout=60,
        ).decode()
        lines = output.strip().splitlines()
        assert len(lines) == len(expect), output[:300]
        assert [
            {"none": "incomparable", "some true": "changed", "some false": "same"}[line]
            for line in lines
        ] == expect
    put(root / "RunCodes.lean", test.encode())
    put(root / "case-check.log", output.encode())
    hs = reg["extras"]["criminal"]
    assert len(set(hs["approval"])) == 1 and len(set(hs["punishedAtFirstInstance"])) == 2
    old, new = reg["extras"]["civil"]["awardInYuan"]
    assert old > 0 and new > 0 and old != new
    measures = dict(
        control=control,
        synthetic=len(calls) - len(control),
        cross_domain_readings=dict(collections.Counter(v for k, v in control)),
        labor=[(k, v) for k, v in control if k.startswith("L")],
        mapped_sources=sorted(src),
    )
    put(
        root / "case-check.json",
        (json.dumps(measures, ensure_ascii=False, indent=2, sort_keys=True) + "\n").encode(),
    )
    assert len(control) == 11 and measures["cross_domain_readings"] == {
        "same": 4,
        "changed": 4,
        "incomparable": 3,
    }
    print("case PASS", measures["cross_domain_readings"], "synthetic", measures["synthetic"])


if __name__ == "__main__":
    check()
