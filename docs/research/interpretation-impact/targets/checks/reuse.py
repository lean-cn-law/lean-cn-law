"""Isolated reuse test on a fixed set of case observations."""
from hashlib import sha256
from pathlib import Path
from itertools import combinations, product
import json
import re
import sys

if not __debug__:
    sys.exit("assertions required")
root = Path(__file__).resolve().parent
payload = (root / "inputs.json").read_bytes()
digest = sha256(payload).hexdigest()
assert digest == "43466f3bcfe39ad9087c1be31ff45464ecf3f42c11cb950a30d2bc3a37be30ce"
rec = json.loads(payload)["records"]

def row(ids, coarse, extra, x, y):
    return dict(ids=ids, coarse=coarse, extra=extra, pair=[x,y], same=(x == y))

# Frozen direction codes, not a Chinese-language parser.
directions = {"P1": (True, False), "P2": (True, False),
              "P3": (True, True),  "P4": (False, True)}
admin = []
for case,(first,affirm) in directions.items():
    record = rec[case]
    assert ("维持原判" in record["reported"]) == affirm
    assert ("撤销" in record["facts"]) == first
    second_token = "撤销" in record["reported"]
    assert second_token != affirm
    r = row([case], first == second_token, affirm, first, first if affirm else False)
    assert list(map(int,record["observation"].split("/"))) == [r["coarse"], r["same"]]
    admin.append(r)

def months(value):
    m = re.fullmatch(r"(\d+)年(?:(\d+)个月)?", value)
    return 12*int(m[1])+int(m[2] or 0)

def band(xs):
    assert xs and all(6 <= m <= 180 for m in xs)
    n = sum(xs)
    return (max(xs), min(n, 240 if n < 420 else 300))

ranges = {}
for k in ["C1","C2","C3"]:
    term = list(map(months,rec[k]["facts"].split("、")))
    bounds = band(term)
    assert list(map(int,rec[k]["observation"].split("/")))[:2] == list(bounds)
    ranges[k] = bounds
assert "没有分列" in rec["C4"]["facts"]

def compare(ids, a, b, point=150):
    return row(ids, a[1] == b[1], a[0] == b[0],
               a[0] <= point <= a[1], b[0] <= point <= b[1])

numeric = [compare([i,j],ranges[i],ranges[j]) for i,j in combinations(ranges,2)]
assert [r["same"] for r in admin] == [False,False,True,True]
assert [r["same"] for r in numeric] == [True,False,False]
synth = [compare(["X1","X2"],band([100,40]),band([100,60])),
         compare(["X2","X3"],band([100,60]),band([100,70]))]
assert [r["same"] for r in synth] == [False,True]

# Direct finite identification by the absence of collisions on the visible key.
def exact(rows, ask):
    table = {}
    for r in rows:
        k = r["coarse"]
        observation = k, r["extra"] if k in ask else None
        if table.setdefault(observation,r["same"]) != r["same"]:
            return False
    return True

def states(rows):
    names = {(): "empty", (True,): "maintained", (False,): "changed",
             (False,True): "mixed"}
    return {str(k): names[tuple(sorted({r["same"] for r in rows if r["coarse"] == bool(k)}))]
            for k in (0,1)}

masks = [[],[0],[1],[0,1]]
def audit(rows):
    checked = 0
    for use in product((False,True),repeat=len(rows)):
        part = [r for r,use_row in zip(rows,use) if use_row]
        mixed = {int(k) for k,v in states(part).items() if v == "mixed"}
        full = exact(part,[0,1])
        for plan in masks:
            assert exact(part,plan) == (full and mixed.issubset(plan))
            checked += 1
    return dict(rows=rows, states=states(rows), sufficient=[m for m in masks if exact(rows,m)],
                sublist_masks=checked)

report = dict(input_sha256=digest,admin=audit(admin),numeric=audit(numeric),
              ranges=ranges, missing=["C4"], synthetic=audit(synth))
assert report["admin"]["sufficient"] == [[1],[0,1]]
assert report["numeric"]["sufficient"] == [[0],[0,1]]
assert report["synthetic"]["sufficient"] == []
print(json.dumps(report,indent=2,ensure_ascii=False))
