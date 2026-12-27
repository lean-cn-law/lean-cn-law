"""Exhaustive five-field check. Every number is distinct from measured wall time."""

import collections
import functools
import itertools as it
import json
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root))
from reference import grid, ref  # noqa: E402 - use the isolated copy under -I

if not __debug__:
    raise RuntimeError("Assertions required")
axes = ("years", "conduct", "harm", "egregious", "approved")


def bits(r):
    return (
        r["years"] in [12, 13],
        r["conduct"] in ["intentionalHomicide", "intentionalInjury"],
        r["harm"] in ["death", "serious11"],
        r["egregious"],
        r["approved"],
    )


def expected(x):
    return int(all(x))


def key(x):
    return "".join(str(int(b)) for b in x)


def measure():
    rows = grid()
    n = len(rows)
    lines = (root / "detector.tsv").read_text(encoding="utf8").splitlines()
    X = collections.Counter()
    changes = []
    for i, (r, line) in enumerate(zip(rows, lines, strict=True), 1):
        j, g, u = line.split("\t")
        b = bits(r)
        actual = ref(r, True) != ref(r, False)
        assert j == str(i) and g == key(b) and u == str(int(actual)) * 3 + "00"
        assert actual == all(b)
        X[b] += 1
        if actual:
            changes.append(r["id"])
    assert len(X) == 32
    assert changes == json.loads((root / "age-summary.json").read_bytes())["changes"]
    masks = list(it.product((0, 1), repeat=5))

    def extends(b, z, m):
        return all(not take or f == g for take, f, g in zip(m, b, z))

    def solutions(pool, b):
        return [
            mask
            for mask in masks
            if all(expected(b) == expected(z) for z in pool if extends(b, z, mask))
        ]

    certs = []
    rec = {"hold": 0, "determinate_same": 0, "determinate_change": 0}
    mincost = 0
    for b, freq in sorted(X.items()):
        valid = solutions(X, b)
        assert valid == [
            m for m in masks if all(m) or any(take and not x for x, take in zip(b, m))
        ]
        cost = min(map(sum, valid))
        assert cost == (5 if all(b) else 1)
        mincost += freq * cost
        certs.append(
            {
                "bits": key(b),
                "rows": freq,
                "cost": cost,
                "masks": len(valid),
                "min_witnesses": [key(m) for m in valid if sum(m) == cost],
            }
        )
        for m in masks:
            name = (
                ("determinate_change" if expected(b) else "determinate_same")
                if m in valid
                else "hold"
            )
            rec[name] += freq
    sliced_asks = collections.Counter()
    for partial in it.product((False, True, None), repeat=5):
        possible = {all(b) for b in X if all(v is None or v == e for v, e in zip(partial, b))}
        assert possible
        best = "hold" if len(possible) > 1 else ("yes" if True in possible else "no")
        tri = "no" if False in partial else ("hold" if None in partial else "yes")
        assert tri == best
        sliced_asks[tri] += 1

    def scans(p):
        return sum(
            f * next((j + 1 for j, t in enumerate(p) if not b[t]), 5) for b, f in X.items()
        )

    costs = [(scans(p), p) for p in it.permutations(range(5))]
    least = min(t for t, _ in costs)

    # Every adaptive policy for this conjunction can stop when it sees zero;
    # all continuations after a true test depend only on the remaining order.
    @functools.lru_cache(None)
    def opt(seen):
        allowed = [(b, f) for b, f in X.items() if all(b[k] for k in seen)]
        if len({expected(b) for b, f in allowed}) == 1:
            return 0
        return sum(f for b, f in allowed) + min(
            opt(seen | {i}) for i in range(5) if i not in seen
        )

    assert least == opt(frozenset())
    assert scans((1, 0, 2, 3, 4)) == least
    diag = [(v, v, True, True, True) for v in [False, True]]
    assert min(map(sum, solutions(diag, diag[1]))) == 1
    # Change one independent gate on the 1,296 rows. Include all old/new gate pairs.
    cross = collections.Counter()
    for r in rows:
        a, b = ref(r, False), ref(r, True)
        for g, h in it.product((0, 1), repeat=2):
            c = (a and bool(g)) != (b and bool(h))
            cross[("TP" if c else "FP") if a != b else ("FN" if c else "TN")] += 1
    # Every individual grouped test is necessary on the product domain.
    lost = {}
    for j in range(5):
        bad = [
            r["id"]
            for r in rows
            if all(v for k, v in enumerate(bits(r)) if k != j) and not all(bits(r))
        ]
        assert bad
        lost[axes[j]] = {"count": len(bad), "first": bad[0]}
    # Same aggregate can conceal different sets. Exchanging a yes/no
    # observation in the 13-year pair preserves the totals.
    fake = (set(changes) - {"R0436"}) | {"R0435"}
    assert fake != set(changes) and len(fake) == len(changes)
    # Compare identical model semantics under coarser / finer trace policies.
    un = [r for r in rows if r["id"] not in changes]

    def short(r, p):
        b = bits(r)
        return next((axes[i] for i in p if not b[i]), "all")

    flip = [r for r in rows if short(r, (0, 1, 2, 3, 4)) != short(r, (1, 0, 2, 3, 4))]
    # Projections of identical return values: answer only, branch, version.
    path_counts = dict(
        result_only=0,
        age_window_split=sum(12 <= r["years"] < 14 for r in un),
        receiver=sum(r["years"] < 14 for r in un),
        versioned=len(un),
    )
    return dict(
        order=axes,
        groups=certs,
        rows=n,
        disclosure_cases=n * len(masks),
        weighted=rec,
        distinct_partial=dict(sliced_asks),
        full_scan=n * 5,
        offline_cert_cost=mincost,
        permutations=len(costs),
        best_fixed=least,
        worst_fixed=max(x for x, _ in costs),
        first_natural=scans(tuple(range(5))),
        best_orders=[[axes[k] for k in p] for z, p in costs if z == least],
        dynamic_cost=opt(frozenset()),
        correlated_positive_example=1,
        gates_full_cross=dict(cross),
        omission=lost,
        reprioritized_first_failure=len(flip),
        same_value_trace_difference=path_counts,
        same_count_false_set=sorted(fake),
    )


if __name__ == "__main__":
    d = measure()
    f = root / "costs.json"
    s = (json.dumps(d, sort_keys=True, indent=2) + "\n").encode()
    if f.exists():
        assert f.read_bytes() == s
    else:
        f.write_bytes(s)
    print(
        "costs PASS",
        {
            k: v
            for k, v in d.items()
            if k not in ["groups", "best_orders", "omission", "same_count_false_set"]
        },
    )
