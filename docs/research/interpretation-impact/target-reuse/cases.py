"""Replay case projections and controls. The solver sees arguments, never labels."""

import collections
import json
import sys
from pathlib import Path

from build import ROOT, lean

if not __debug__:
    raise RuntimeError("Assertions required")


def inp(name):
    return json.loads((ROOT / "inputs" / name).read_bytes())


def receipts():
    sources = inp("sources.json")
    receipt = inp("source-receipts.json")
    # Offline source metadata only. Selecting and interpreting these passages is manual.
    assert len(sources) == len(receipt) == 18
    assert {s["id"] for s in sources} == receipt.keys()
    for s in sources:
        r = receipt[s["id"]]
        assert r["http"] == 200 and len(r["raw_sha256"]) == 64
        assert r["hits"] == [True] * len(s["anchors"]) and s["anchors"]
    return dict(
        records=len(sources),
        distinct_urls=len({s["url"] for s in sources}),
        anchors=sum(len(r["hits"]) for r in receipt.values()),
    )


def replay(out):
    result = receipts()
    rows = inp("cases.json")["cases"]
    index = {s["id"] for s in inp("sources.json")}
    assert {r["id"] for r in rows} == {k for k in index if k.startswith("C")}
    assert all(set(r["related"]) <= index for r in rows)
    tasks = [a for r in rows for a in r["projection"]]
    controls = [
        "F,P,0,1,10000",
        "F,S,1,1,10000",
        "F,S,1,1,9999",
        "F,S,1,1,10001",
        "F,S,1,2,10000",
        "F,S,1,2,9999",
        "D,established,14",
        "D,established,18",
        "W,suit,100,0",
        "W,suit,100,101",
        "W,suit,100,100",
        "W,suit,100,_",
    ]
    data = tasks + controls
    _, got = lean(["--run", "CaseCmd.lean", *data])
    res = got.splitlines()
    assert len(data) == len(res)
    keys = []
    obs = {}
    xs = {}
    i = 0
    for r in rows:
        k = r["id"]
        assert k not in keys
        keys.append(k)
        obs[k] = res[i : i + len(r["projection"])]
        xs[k] = r["fen"]
        i += len(r["projection"])
    assert keys == [f"C{n:02d}" for n in range(1, 11)]
    a, b = xs["C01"]
    assert (a, b) == (46 * 100000, 10 * 46 * 220)
    assert obs["C01"] == [f"1,{a},{b}"] and a != b
    price, accepted, pay = xs["C02"]
    assert (price, pay) == (45 * accepted, 10 * accepted)
    assert obs["C02"] == [f"2,{10 * price},{10 * price}", f"2,{pay},{pay}", "0,_,_"]
    c, d = xs["C03"]
    assert obs["C03"] == [f"1,{d},{d}"] and 10 * c < d == 100000
    u, v, f = xs["C04"]
    assert f == 10 * (u + v) and obs["C04"] == ["0,_,_", f"1,{f},{f}"]
    x, y, z = xs["C05"]
    assert y == 10 * x and z == 50000 and obs["C05"] == [f"1,{y},{y}"]
    assert obs["C06"][0].split(",") == ["0"] * 11 and obs["C07"] == ["no-input"]
    assert obs["C08"] == ["outside,outside,outside", "missing,contradicted,insufficient"]
    assert obs["C09"][0].split(",") == ["outside"] * 6
    gross, excluded, bill, award, fund, balance = xs["C10"]
    assert gross - excluded == bill and balance == max(fund - award, 0) == 0
    assert obs["C10"] == ["receipt?", f"{award}+{bill - award}"]
    assert bill - award != balance
    z = res[i:]
    assert z[:6] == [
        "2,100000,100000",
        "1,100000,100000",
        "1,100000,100000",
        "1,100010,100010",
        "1,200000,200000",
        "1,200000,199980",
    ]
    assert set(z[6].split(",")) == {"0", "1"} and set(z[7].split(",")) == {"0", "2", "3", "4"}
    assert z[8:] == ["0+100", "receipt?", "100+0", "receipt?"]
    # The last two records deliberately show that raw statuses are a poor substitute
    # for the factual question and for the exact meaning of an entered field.
    result.update(
        public_cases=len(keys),
        projection_calls=i,
        mode="calibration",
        fields=dict(collections.Counter(r["field"] for r in rows)),
        output=obs,
        synthetic=dict(zip(controls, z, strict=True)),
        signed_cases=0,
        legal_generalisations=0,
        holdout=0,
    )
    (out / "cases.json").write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(
        "Public cases PASS", len(keys), "projections", i, "synthetic", len(z), result["anchors"]
    )


if __name__ == "__main__":
    replay(Path(sys.argv[1]).resolve())
