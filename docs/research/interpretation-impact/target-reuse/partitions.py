"""Reproduce the two partial domains, then quantify the cost of missing anchor facts."""

import csv
import sys
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path

from independent import AGE, F2, bits, food, function, receipt, rows_hash, save


def idxs(xs):
    return [frozenset(c) for n in range(len(xs) + 1) for c in combinations(xs, n)]


def alphabet(n):
    return product((0, 1, 2), repeat=n)


def vector(s):
    return "".join("?" if x == 2 else str(x) for x in s)


def matches(s, t):
    return all(a == 2 or a == b for a, b in zip(s, t, strict=True))


def category(old, ys):
    if not ys:
        return "empty"
    if ys == {old}:
        return "old_only"
    if old in ys:
        return "mixed"
    return "different_single" if len(ys) == 1 else "different_several"


def compress(fam):
    return {p for p in set(fam) if not any((q & p) == q and q != p for q in set(fam))}


def bitsets(f, n):
    return [k for k in range(n) if (f >> k) & 1]


def universal(out, small):
    assert len(small) == 2048
    groups = defaultdict(set)
    allf = []
    for k in range(256):
        a = bitsets(k, 8)
        red = compress(a)
        allf.append((set(a), red))
        trace = tuple(int(any(not (m & s) for m in a)) for s in range(8))
        for s, b in enumerate(trace):
            assert small[k, s] == (b, b, len(red))
        groups[trace].add(frozenset(red))
    # Every pair of indistinguishable representations has the same frontier.
    assert all(len(v) == 1 for v in groups.values())
    n_equiv = 0
    directed = 0
    unsafe = 0
    recovered = 0
    cut_loss = 0
    for A, good_frontier in allf:
        for B, bad_frontier in allf:
            assert compress(good_frontier | bad_frontier) == compress(A | B)
            u = all(
                not any(not (m & s) for m in A) or any(not (m & s) for m in B) for s in range(8)
            )
            v = all(any((a & b) == b for b in B) for a in A)
            assert u == v
            directed += u
            n_equiv += good_frontier == bad_frontier
            # A is good and B is bad. Dropping nonminimal bad because of good is unsound.
            wrong = compress(A | B) & B
            for s in range(8):

                def can(xs):
                    return any((value & s) == 0 for value in xs)

                mayGood, mayBad = can(A), can(B)
                copy = mayGood and not mayBad
                assert (can(good_frontier) and not can(bad_frontier)) == copy
                bad_skip = can(compress(A | B)) and not can(wrong)
                unsafe += int(bad_skip and not copy)
                recovered += int(copy)
        for m in A:
            # Drop a real row and ask all eight questions. A set has no duplicate rows here.
            naive = good_frontier - {m}
            for s in range(8):

                def can(xs):
                    return any((value & s) == 0 for value in xs)

                cut_loss += can(A - {m}) != can(naive)
    assert unsafe > 0 and cut_loss > 0
    return dict(
        families=256,
        observations=8,
        truth_tables=len(groups),
        pairs=65536,
        equivalent_pairs=n_equiv,
        directed_inclusions=directed,
        paired_queries=65536 * 8,
        exact_skip=recovered,
        unsound_if_minimise_then_colour=unsafe,
        delete_queries=sum(len(a) * 8 for a, _ in allf),
        loss_if_delete_from_frontier=cut_loss,
    )


def query_sets(worlds):
    if not worlds:
        return "no-domain", "-"
    pairs = [(u, v) for u, v in combinations(worlds, 2) if food(u) != food(v)]
    tests = []
    for S in idxs(range(5)):
        if all(any(u[j] != v[j] for j in S) for u, v in pairs):
            tests.append(S)
    floor = min(map(len, tests))
    if floor == 0:
        return "0", "[]"
    return str(floor), ",".join("".join(map(str, sorted(S))) for S in tests if len(S) == floor)


def validate(out, ext):
    raw = {}
    tiny = {}
    for line in (out / "mask.tsv").read_text("utf8").splitlines():
        p = line.split("\t")
        if p[0] == "T":
            k, j, a, b, c = map(int, p[1:])
            assert (k, j) not in tiny
            tiny[k, j] = (a, b, c)
        else:
            k, prior, obs, mode, copy, deny, image = p
            key = k, int(prior), obs, int(mode)
            assert key not in raw
            raw[key] = (int(copy), int(deny), image)
    assert len(raw) == 2448
    partial = []
    summary = defaultdict(Counter)
    transition = defaultdict(Counter)
    countQ = Counter()
    fullAnchor = Counter()
    splitrows = []
    prefixes = {
        "empty": "hold:empty",
        "old_only": "copy",
        "mixed": "need:evidence",
        "different_single": "need:recompute",
        "different_several": "need:recompute",
    }
    allRows = []
    for goal in "AFJ":
        states = AGE if goal == "A" else F2
        n = len(states[0])
        for old in range(3 if goal == "J" else 2):
            for obs in alphabet(n):
                code = vector(obs)
                pool = [s for s in states if matches(obs, s)]
                truth = {function(goal, s) for s in pool}
                w = category(old, truth)
                summary["wide_" + goal][w] += 1
                assert raw[goal, old, code, 0] == (int(w == "old_only"), 0, bits(sorted(truth)))
                mask = sum(1 << states.index(s) for s in pool)
                partial.append([goal, old, code, prefixes[w], mask, bits(sorted(truth)), 0])
                if goal == "A":
                    continue

                def fixed(a, b):
                    return (a[0], a[3], a[4]) == (b[0], b[3], b[4])

                possibleOld = [t for t in states if function(goal, t) == old]
                joined = [t for t in pool if any(fixed(t, s) for s in possibleOld)]
                constrained = {function(goal, t) for t in joined}
                new = category(old, constrained)
                summary["fixed_" + goal][new] += 1
                transition[goal][w + " => " + new] += 1
                assert raw[goal, old, code, 1] == (
                    int(new == "old_only"),
                    0,
                    bits(sorted(constrained)),
                )
                allRows.append(
                    [goal, old, code, bits(sorted(truth)), w, bits(sorted(constrained)), new]
                )
                if w == "different_several":
                    assert goal == "J"
                    q, cost = query_sets(pool)
                    r, use = query_sets(joined)
                    if new == "different_several":
                        assert (old, r, use) == (2, "1", "3")
                    countQ[(q, r, new)] += 1
                    splitrows.append(
                        [
                            old,
                            code,
                            bits(sorted(truth)),
                            bits(sorted(constrained)),
                            new,
                            q,
                            cost,
                            r,
                            use,
                        ]
                    )
        if goal == "A":
            continue
        for anchor in states:
            for obs in alphabet(n):
                outcomes = {
                    function(goal, t) for t in states if fixed(anchor, t) and matches(obs, t)
                }
                c = category(function(goal, anchor), outcomes)
                assert c != "different_several"
                if goal == "J":
                    fullAnchor[c] += 1
    assert len(partial) == len({tuple(r[:3]) for r in partial}) == 1233
    assert rows_hash(partial) == ext["partial_sha256"]
    save(out, "partial.json", partial)
    assert len(splitrows) == 53
    for name, headers, rows in [
        ("anchors.tsv", "target old facts wide wide_status fixed fixed_status", allRows),
        (
            "split53.tsv",
            "old facts wide fixed narrowed_status wide_min wide_probes narrow_min narrow_probes",
            splitrows,
        ),
    ]:
        with (out / name).open("w", encoding="utf8", newline="") as f:
            w = csv.writer(f, delimiter="\t", lineterminator="\n")
            w.writerow(headers.split())
            w.writerows(rows)
    stats = dict(
        domain=summary,
        transition=transition,
        full_anchor_joint=fullAnchor,
        split53={str(k): v for k, v in countQ.items()},
        small=universal(out, tiny),
    )
    save(out, "partial-review.json", stats)
    print(summary)
    print(transition["J"])
    print(countQ)
    print(fullAnchor)
    print(stats["small"])


if __name__ == "__main__":
    validate(Path(sys.argv[1]).resolve(), receipt())
