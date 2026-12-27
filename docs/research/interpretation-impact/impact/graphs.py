"""Brute-force signed and general equivalence closures. Compare with
independent model enumeration, including inconsistent books. No graph packages."""

import collections
import itertools as it
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")
root = Path(__file__).resolve().parent


def variants(n):
    yield from (
        f
        for f in it.product(range(n), repeat=n)
        if all(a <= max(f[:k], default=-1) + 1 for k, a in enumerate(f))
    )


def reach(n, es):
    adj = [[] for _ in range(n)]
    for x, y, b in es:
        adj[x].append((y, b))
        adj[y].append((x, b))
    closure = []
    for i in range(n):
        q = [(i, 0)]
        seen = set(q)
        for u, w in q:
            for v, c in adj[u]:
                if (v, w ^ c) not in seen:
                    seen.add((v, w ^ c))
                    q.append((v, w ^ c))
        closure.append(seen)
    return closure


def solve(n, edges, boolean):
    c = reach(n, edges if boolean else [r for r in edges if not r[2]])
    if boolean:
        if any((x, 1) in c[x] for x in range(n)):
            return None
    elif any((v, 0) in c[u] and d for u, v, d in edges):
        return None

    def answer(x, y):
        if (y, 0) in c[x]:
            return 0
        if boolean:
            return 1 if (y, 1) in c[x] else 2
        for u, v, d in edges:
            if d and (((u, 0) in c[x] and (v, 0) in c[y]) or ((u, 0) in c[y] and (v, 0) in c[x])):
                return 1
        return 2

    return answer


def brute(n, edges, labels):
    return [f for f in labels if all((f[x] != f[y]) == bool(k) for x, y, k in edges)]


def check(n=4):
    pairs = list(it.combinations(range(n), 2))
    labels = list(it.product([0, 1], repeat=n))
    parts = list(variants(n))
    tally = collections.Counter()
    example = {}
    for book in it.product(range(4), repeat=len(pairs)):
        edges = [(*p, k) for k in (0, 1) for p, d in zip(pairs, book) if d & (1 << k)]
        scores = []
        for handle, array, b in [("boolean", labels, True), ("unbounded", parts, False)]:
            f = solve(n, edges, b)
            ms = brute(n, edges, array)
            assert bool(ms) == (f is not None)
            if not ms:
                tally[handle + "_impossible"] += 1
                scores.append(None)
                continue
            tally[handle + "_live"] += 1
            r = []
            for x, y in pairs:
                outcomes = {int(m[x] != m[y]) for m in ms}
                tag = next(iter(outcomes)) if len(outcomes) == 1 else 2
                assert tag == f(x, y)
                tally[handle + ["_equal", "_different", "_unknown"][tag]] += 1
                r.append(tag)
            scores.append(r)
        if scores[0]:
            assert scores[1]
            for i, (a, b) in enumerate(zip(*scores)):
                assert b == 2 or a == b
                if b == 2 and a != 2:
                    tally["loss_2_to_open"] += 1
                    example.setdefault("lose_" + str(a), dict(edges=edges, query=pairs[i]))
        elif scores[1]:
            tally["binary_reject_but_open_live"] += 1
            example.setdefault("odd", dict(edges=edges))
    for k in ["boolean", "unbounded"]:
        assert tally[k + "_impossible"] + tally[k + "_live"] == 4 ** len(pairs)
        assert sum(tally[k + t] for t in ["_equal", "_different", "_unknown"]) == tally[
            k + "_live"
        ] * len(pairs)
        assert solve(n, [(0, 0, 1)], k == "boolean") is None
    return dict(
        n=n,
        books=4 ** len(pairs),
        pairs=len(pairs),
        bool_maps=len(labels),
        partitions=len(parts),
        counts=tally,
        examples=example,
    )


if __name__ == "__main__":
    if not (root / "modules.json").is_file():
        raise SystemExit("Use impact/replay.py to run inside the temporary workspace.")
    d = check()
    f = root / "graphs.json"
    s = (json.dumps(d, sort_keys=True, indent=2) + "\n").encode()
    if f.exists():
        assert f.read_bytes() == s
    else:
        f.write_bytes(s)
    print("graphs PASS", dict(d["counts"]))
