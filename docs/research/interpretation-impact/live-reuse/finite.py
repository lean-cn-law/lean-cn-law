"""Exhaust all positive rule systems on two nodes, independently of Lean iteration."""

from collections import Counter
from itertools import product

NODES = range(2)
MASKS = range(4)
GRAPHS = range(256)


def decode(g):
    # Four bits per node. A set bit names an alternative set of premises.
    return [[p for p in MASKS if g & (1 << (4 * i + p))] for i in NODES]


def step(rows, flags):
    return sum(
        1 << i for i in NODES if any(p & flags == p for p in rows[i])
    )


RULES = [decode(g) for g in GRAPHS]


def least(rows):
    # Intersection of all pre-fixed points, not another iteration from zero.
    flags = 3
    for v in MASKS:
        if not (step(rows, v) & ~v):
            flags &= v
    return flags


GROUND = [least(row) for row in RULES]


def certifies(g, h, v, rank):
    for i, row in enumerate(RULES[g]):
        if (1 << i) & h:
            continue
        if (1 << i) & v:
            # Positive flags need one surviving proof of strictly lower rank.
            smaller = sum(1 << j for j in NODES if (rank >> j & 1) < (rank >> i & 1))
            safe = smaller & v & ~h
            if not any((p & safe) == p for p in row):
                return False
        elif any(not (p & ~h & ~v) for p in row):
            return False
    return True


def reach(g, h):
    marked = h
    for _ in NODES:
        marked |= sum(
            1 << j for j in NODES if any(marked & p for p in RULES[g][j])
        )
    return marked


def verify(logs):
    limits, certificates, counts = {}, {}, Counter()
    for line in logs["Probe"].splitlines():
        kind, *fields = line.split("|")
        if kind == "G":
            g, h, v, k, valid, unchecked, actual = map(int, fields)
            key = g, h, v, k
            assert key not in certificates and valid == certifies(*key), key
            x = v & ~h
            for _ in range(h.bit_count()):
                x = (step(RULES[g], x) & h) | (v & ~h)
            assert x == unchecked and actual == GROUND[g], line
            assert not valid or unchecked == actual, line
            certificates[key] = valid
            counts["accepted"] += valid
            counts["unsafe_without_check"] += unchecked != actual
        elif kind == "R":
            g, h, base, lo, hi, stable = map(int, fields)
            assert (g, h) not in limits
            limits[g, h] = base, lo, hi, stable
        else:
            assert kind in ("A", "N", "L"), line

    assert certificates.keys() == set(product(GRAPHS, MASKS, MASKS, MASKS))
    assert limits.keys() == set(product(GRAPHS, MASKS))
    for (g, h), (base, lo, hi, stable) in limits.items():
        possible = [
            r for r in GRAPHS
            if all((1 << i) & h or RULES[g][i] == RULES[r][i] for i in NODES)
        ]
        states = {GROUND[r] for r in possible}
        assert base == GROUND[g] and lo in states and hi in states
        assert all(not (lo & ~x or x & ~hi) for x in states)
        zone = 3 ^ stable
        safe = [s for s in MASKS if all(not ((x ^ base) & ~s) for x in states)]
        assert zone in safe and all(not (zone & ~s) for s in safe)
        assert zone == hi & ~lo and limits[g, zone][3] == stable
        cone = reach(g, h)
        assert not zone & ~cone
        counts["strict_reduction"] += cone != zone
        counts["zone_bits"] += zone.bit_count()
        counts["cone_bits"] += cone.bit_count()
        counts["substitutions"] += len(possible)
        assert any(all(certificates[r, zone, base, k] for r in possible) for k in MASKS)
        for v in MASKS:
            robust = all(not ((x ^ v) & ~h) for x in states)
            assert robust == any(certificates[g, h, v, k] for k in MASKS)
    assert counts == dict(
        accepted=8000, unsafe_without_check=7168, strict_reduction=256,
        zone_bits=1152, cone_bits=1408, substitutions=73984,
    )
    print(f"Rule systems: {len(GRAPHS)}, certificate checks: {len(certificates)}", dict(counts))
