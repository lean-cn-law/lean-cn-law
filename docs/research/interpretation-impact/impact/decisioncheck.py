"""The result cache has separate proof and authorisation inputs.
No field in an engineering card is changed, and no old opinion is imported."""

import itertools
import json
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")
r = Path(__file__).resolve().parent
sys.path.insert(0, str(r))
from reference import grid, ref  # noqa: E402 - use the isolated copy under -I


def run():
    cases = grid()
    settings = list(itertools.product([False, True], repeat=2))
    ans = {}
    count = 0
    data = (r / "decisions.tsv").read_text("utf8").splitlines()

    def b(x):
        return str(int(x))

    for (row, target, gate), line in zip(
        itertools.product(cases, ["19", "38"], [False, True]), data, strict=True
    ):
        idx, t, g, m, x, y, act, out = line.split("\t")
        assert [idx, t, g] == [str(int(row["id"][1:])), target, b(gate)]

        def direct(v):
            return gate and (target == "19" or row["years"] < 16) and ref(row, v)

        old, new = map(direct, [False, True])
        assert (x, y, m) == (b(old), b(new), b(old != new)) and len(act) == len(out) == 4
        for (trust, permit), a, v in zip(settings, act, out, strict=True):
            needed = not (trust and permit and old == new)
            assert a == b(needed) and v == b(new)
            z = ans.setdefault(
                target + "/" + b(gate) + "/" + b(trust) + b(permit), dict(skip=0, reopen=0)
            )
            z["reopen" if needed else "skip"] += 1
            count += 1
    assert len(ans) == 16 and count == 20736
    for k, c in ans.items():
        _, co, policy = k.split("/")
        assert c["reopen"] + c["skip"] == 1296
        if policy == "11":
            assert c["reopen"] == (8 if co == "1" else 0)
        else:
            assert c["skip"] == 0
    result = dict(
        rows=len(cases),
        checks=count,
        mismatches=0,
        scope="Counterfactual model answer cache, independent fixed gates, not permission to reuse prior opinions.",
        key="target / constant gate / target certificate trust then reuse permission",
        policy=ans,
    )
    f = r / "decision-check.json"
    s = (json.dumps(result, sort_keys=True, indent=2) + "\n").encode()
    if f.exists():
        assert f.read_bytes() == s
    else:
        f.write_bytes(s)
    print("decision PASS", count, ans["19/1/11"], ans["19/1/01"])


if __name__ == "__main__":
    run()
