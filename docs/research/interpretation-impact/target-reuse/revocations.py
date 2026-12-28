"""Independent finite checks of interval and provenance theorems.
No production histories are fabricated. Every provenance graph below is synthetic.
"""

import csv
import sys
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

from independent import AGE, F2, function, save
from partitions import compress, matches

if not __debug__:
    raise RuntimeError("Assertions required")


def subsets(mask):
    word = mask
    while True:
        yield mask
        if not mask:
            break
        mask = (mask - 1) & word


def members(m, n):
    return (i for i in range(n) if m & (1 << i))


def bounds():
    # Two distinct witnesses for every one of three values. A policy observes
    # only L and U. Every D in the interval is feasible in this experiment.
    c = Counter()
    pr = Counter()
    for hi in range(64):
        for lo in subsets(hi):
            domains = [lo | x for x in subsets(hi ^ lo)]
            counts = [{w % 3 for w in members(d, 6)} for d in domains]
            both = {w % 3 for w in members(hi, 6)}
            low = {w % 3 for w in members(lo, 6)}
            for old, ok in product(range(3), range(2)):
                c["interval_queries"] += 1
                c["completions"] += len(domains)
                good = [bool(ok and a == {old}) for a in counts]
                every = bool(lo and ok and both <= {old})
                some = bool(ok and low <= {old} and old in both)
                assert every == all(good) and some == any(good)
                c["robust" if every else "uncertain" if some else "never"] += 1
                if hi:
                    live = bool(ok and both == {old})
                    assert live == all(v for v, d in zip(good, domains, strict=True) if d)
                    c["new_if_live_guaranteed"] += live and not every
                # Check that a lower-only policy and an upper-only policy can fail.
                c["unsafe_lower_only"] += bool(ok and low == {old} and not every)
                c["unsafe_upper_only"] += bool(ok and both == {old} and not every)
            for s in range(8):

                def enough(d):
                    seen = {}
                    for w in members(d, 6):
                        if seen.setdefault(w & s, w % 3) != w % 3:
                            return False
                    return True

                truth = all(enough(d) for d in domains)
                hit = all(
                    (x ^ y) & s for x in members(hi, 6) for y in members(hi, 6) if x % 3 != y % 3
                )
                assert truth == hit
                pr["policies"] += 1
                pr["sufficient"] += truth
    assert c["interval_queries"] == 6 * 3**6 and c["completions"] == 6 * 4**6
    assert c["unsafe_lower_only"] and c["unsafe_upper_only"]
    return dict(c, **pr)


def profiles(n):
    # Unique, duplicated, two alternative sources, interlocking shared dependencies,
    # and a no-revocation assumption for a single fact.
    return {
        "distinct": [(1 << i,) for i in range(n)],
        "same_root": [(1, 1) for i in range(n)],
        "alternatives": [(1, 2) for i in range(n)],
        "overlap": [
            (1 | (1 << ((i + 1) % n)), 1 << (i % n), 1 | (1 << (i % n))) for i in range(n)
        ],
        "fixed_first": [(0,) if i == 0 else (1 << i,) for i in range(n)],
    }


def verify(out):
    stats = defaultdict(Counter)
    points = []
    seen = set()
    rows = [row for row in (out / "mask.tsv").read_text("utf8").splitlines() if row[0] != "T"]
    for row in rows:
        k, base, g, paired, keep, denied, image = row.split("\t")
        if paired != "0" or keep != "1":
            continue
        obs = [2 if x == "?" else int(x) for x in g]
        n = len(obs)
        old = int(base)
        worlds = AGE if k == "A" else F2
        truth = {function(k, w) for w in worlds if matches(obs, w)}
        assert truth == {old} and image == base and denied == "0"
        seen.add((k, base, g))
        for name, graph in profiles(n).items():
            origin = 0
            for i, sets in enumerate(graph):
                if obs[i] < 2:
                    for m in sets:
                        origin |= m
            # All proof sets of a literal that excludes a given disagreeing row.
            hit = []
            for w in worlds:
                if function(k, w) == old:
                    continue
                blockers = {p for i, a in enumerate(obs) if a < 2 and w[i] != a for p in graph[i]}
                assert blockers
                hit.append(compress(blockers))
            failed = []
            for off in subsets(origin):
                weakened = [
                    a if any(not (p & off) for p in graph[i]) else 2 for i, a in enumerate(obs)
                ]
                after = {function(k, w) for w in worlds if matches(weakened, w)}
                assert old in after
                invalid = any(all(p & off for p in proofsets) for proofsets in hit)
                assert invalid == (after != {old}), (name, off, k, base, g)
                stats[name]["queries"] += 1
                if invalid:
                    failed.append(off)
                # Compare every two-stage revocation against the original calculation.
                for prefix in subsets(off):
                    delta = off ^ prefix
                    if any(all(p & prefix for p in ps) for ps in hit):
                        continue
                    broken = any(all(p & delta for p in ps if not (p & prefix)) for ps in hit)
                    assert broken == invalid
                    stats[name]["two_stage"] += 1
            floor = min((q.bit_count() for q in failed), default=None)
            stats[name]["skips"] += 1
            stats[name]["reopen"] += len(failed)
            stats[name]["minimum_" + str(floor)] += 1
            witness = min((q for q in failed if q.bit_count() == floor), default=None)
            if witness is not None:
                assert any(all(p & witness for p in ps) for ps in hit)
                assert not any(
                    all(p & x for p in ps)
                    for ps in hit
                    for x in subsets(origin)
                    if x.bit_count() < floor
                )
            points.append((k, base, g, name, origin, floor, witness, len(failed)))
    assert len(seen) == 265 and len(points) == 1325
    assert stats["distinct"]["minimum_2"] > 0
    assert stats["same_root"]["minimum_1"] == stats["alternatives"]["minimum_2"] == 265
    with (out / "minimum-cuts.tsv").open("w", encoding="utf8", newline="") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(
            [
                "target",
                "old",
                "observation",
                "provenance",
                "source_bits",
                "minimum",
                "one_minimum_cut",
                "unsafe_subsets",
            ]
        )
        writer.writerows(points)
    result = {
        "by_profile": stats,
        "bounds": bounds(),
        "anchors": len(seen),
        "profiles": len(points),
    }
    save(out, "revocation.json", result)
    print(
        "Revocation",
        len(seen),
        sum(v["queries"] for v in stats.values()),
        sum(v["two_stage"] for v in stats.values()),
        result["bounds"],
    )


if __name__ == "__main__":
    verify(Path(sys.argv[1]).resolve())
