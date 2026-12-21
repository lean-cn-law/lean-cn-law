"""Test the scope sandwich and minimum evidence for retiring IDs.
The hypothetical removals below are probes, never an assertion of legal retirement."""

import json
import sys
from collections import Counter
from pathlib import Path

P = Path(__file__).resolve().parent
sys.path.insert(0, str(P))
from replay import combos, cut, hits, load, mat, rows

work = P / "result/guards"
work.mkdir(exist_ok=True, parents=True)


def save(p, v):
    (work / p).write_bytes(
        (json.dumps(v, ensure_ascii=False, sort_keys=True, indent=1) + "\n").encode()
    )


def solver(A, B, L, U, Z):
    # All names in L are confirmed present. U-L may or may not be valid.
    assert L <= U and all(q <= L for q in B) and Z <= B and all(q <= U for q in A)

    def shrink(t):
        return cut({q & t for q in A}, B)

    def robust(t):
        return all(hits(p, B) == hits(p, Z) for p in combos(t) if hits(p, A))

    # Inclusion, counterplans, necessary retirements and finite guards are independent checks.
    ZZ = shrink(U)
    for p in combos(U - L):
        assert shrink(L) <= shrink(L | p) <= ZZ
        assert robust(L | p) == (shrink(L | p) <= Z)
    bad = [p for p in combos(U) if hits(p, A) and hits(p, Z) and not hits(p, B)]
    cert = []
    for t in combos(U - L):
        common = U - t
        ok = robust(common)
        w = next((x for x in bad if not x & t), None)
        assert ok == hits(t, bad) == (w is None)
        tests = {x for x in B if not any(z <= x for z in Z)}
        explanation = {q: sorted([sorted(p - q) for p in A if (p - q) <= t]) for q in tests}
        assert all(explanation.values()) == ok
        if not ok:
            x = next(q for q in rows(tests) if not explanation[frozenset(q)])
            w = common - set(x)
            assert w in bad and not w & t
        cert.append(
            dict(
                exclude=sorted(t),
                probes=rows(shrink(common)),
                suffices=ok,
                leak=None if ok else sorted(w),
                reasons=[
                    dict(target=q, alternatives=explanation[frozenset(q)]) for q in rows(tests)
                ],
            )
        )
    optimum = min((len(s["exclude"]) for s in cert if s["suffices"]), default=None)
    return dict(
        missing=rows(ZZ - Z),
        adverse=rows(bad),
        checks=cert,
        minimum=optimum,
        ties=[p["exclude"] for p in cert if p["suffices"] and len(p["exclude"]) == optimum],
    )


records = []
guards = ["import Guard637", "open Joint637.Scope S7.Finite", ""]
show = lambda x: json.dumps(x, ensure_ascii=True, separators=(",", ":"))
for batch in load("result/menus/runs.json"):
    A = mat(batch["old"])
    B = mat(batch["new"])
    L = frozenset(batch["ids"])
    U = L | frozenset(batch["retired"])
    Z = cut({q & L for q in A}, B)
    assert Z == mat(batch["scopeMin"] or []) and cut(A, B) == mat(batch["base"])
    c = solver(A, B, L, U, Z)
    assert (c["minimum"] == 0) == (Z == cut(A, B))
    # Compare an unsafe inference that treats absence in blockers as retirement.
    only = frozenset().union(*B)
    # The second interval assumes already certified V-L; old rows must first be projected to L.
    naive = solver(frozenset(q & L for q in A), B, only, L, cut({q & only for q in A}, B))
    check = len(c["checks"])
    for t in c["checks"]:
        v = U - set(t["exclude"])
        guards.append(
            "#guard reduce (restrictNames "
            + show(rows(A))
            + " "
            + show(sorted(v))
            + ") "
            + show(rows(B))
            + " == "
            + show(t["probes"])
        )
    if batch["eligible"] and batch["sameLabel"]:
        status = "eligible"
    elif not batch["sameLabel"]:
        status = "label-changed"
    else:
        status = "no-old-pass"
    records.append(
        dict(
            name=batch["target"],
            source=batch["source"],
            group=batch["group"],
            state=status,
            independentlyEnumerated=L != only,
            proper=c,
            inferredFromNegativeRows=naive,
        )
    )
controls = {}
A = mat([["n", "t"]])
B = mat([["t"]])
controls["missing-name"] = solver(A, B, frozenset("t"), frozenset("tn"), frozenset())
assert controls["missing-name"]["ties"] == [["n"]] and controls["missing-name"]["adverse"] == [
    ["n"]
]
# A substantial risk of substitution: obsolete credentials or the price of obtaining exclusions.
for x in records:
    if x["name"] == "A06":
        assert x["proper"]["ties"] == [["n"]]
    if x["name"] == "D05":
        assert x["proper"]["ties"] == [["award", "duplicate"]]
for mode in ("all", "bundled"):
    valid = [p for p in combos("ab") if mode == "all" or len(p) != 1]
    targets = mat([["a"], ["b"]])
    enough = [z for z in combos(targets) if all(hits(p, targets) == hits(p, z) for p in valid)]
    controls[mode] = [rows(z) for z in enough if not any(t < z for t in enough)]
assert len(controls["all"]) == 1 and len(controls["bundled"]) == 2
for mode, faults in [("separate", ["A", "B", "C"]), ("linked", ["AB", "C"])]:
    safe = [p for p in combos("ABC") if all(p - set(x) for x in faults)]
    best = min(map(len, safe))
    controls[mode] = {
        "full": frozenset("ABC") in safe,
        "cost": best,
        "winners": rows(p for p in safe if len(p) == best),
    }
assert [len(controls[x]["winners"]) for x in ["separate", "linked"]] == [3, 2]
guards += [
    '#guard reduce (restrictNames [["n","t"]] ["t"]) [["t"]] == []',
    '#guard reduce (restrictNames [["n","t"]] ["n","t"]) [["t"]] == [["t"]]',
    '#guard check [["n","t"]] ["n"] && !(check [["t"]] ["n"])',
    '#guard check [] ["a"] && !(check [[]] ["a"])',
    '#guard ([[],["a","b"]] : Bank).all (fun p => check [["a"]] p == check [["b"]] p)',
    '#guard check [["a"]] ["a"] && !(check [["b"]] ["a"])',
]
brief = {
    "guards": len(guards) - 3,
    "intervals": len(records),
    "testedMasks": sum(len(v["proper"]["checks"]) for v in records),
    "statuses": dict(Counter(v["state"] for v in records)),
}
for n in ("proper", "inferredFromNegativeRows"):
    brief[n] = {
        k: [v["name"] for v in records if v["state"] == k and v[n]["minimum"] != 0]
        for k in brief["statuses"]
    }
save("intervals.json", records)
save("negative.json", controls)
save("summary.json", brief)
(work / "Contrasts637.lean").write_bytes(("\n".join(guards) + "\n").encode())
print(brief)
