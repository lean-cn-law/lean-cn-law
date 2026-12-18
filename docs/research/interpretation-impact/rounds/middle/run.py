"""Finite replays of selected experiments from rounds 16–26."""

import argparse
import hashlib
import json
from functools import reduce
from itertools import combinations, permutations, product
from operator import and_, or_
from pathlib import Path


def check(actual, expected):
    if actual != expected:
        raise ValueError(f"got {actual!r}, expected {expected!r}")


def data(name, digest):
    raw = Path(__file__).with_name(name).read_bytes().replace(b"\r\n", b"\n")
    check(hashlib.sha256(raw).hexdigest(), digest)
    return json.loads(raw)


def subsets(items):
    values = tuple(items)
    for n in range(len(values) + 1):
        yield from combinations(values, n)


def minimal(masks):
    return [s for s in masks if not any(t != s and t & s == t for t in masks)]


def r16():
    changed = hidden = 0
    for partial in product((None, 0, 1), repeat=3):
        pairs = {((a or b) and not c, a or (b and not c))
                 for a, b, c in product(range(2), repeat=3)
                 if all(x in (None, y) for x, y in zip(partial, (a, b, c)))}
        different = {x for x, _ in pairs} != {y for _, y in pairs}
        changed += different
        hidden += not different and any(x != y for x, y in pairs)
        if partial == (1, 0, 1):
            check(pairs, {(False, True)})
    check((changed, hidden), (9, 3))
    return dict(changed=changed, hidden=hidden)


def r17():
    rules = [(1, 0), (2, 0), (1, 1), (1, 3)]
    # Intersection of all models of each rule book.
    values = []
    for book in range(16):
        values.append(reduce(and_, (m for m in range(4)
                                    if all(m & head or m & body != body
                                           for i, (head, body) in enumerate(rules)
                                           if book >> i & 1))))
    misses = total = 0
    for family in subsets(range(16)):
        if not family:
            continue
        total += 1
        supports = [b for b in family if values[b] & 1]
        possible = any(values[b] == 1 for b in family)
        cores = minimal(supports)
        check(any(values[b] == 1 for b in cores), possible)
        if possible:
            size = min(map(int.bit_count, cores))
            misses += not any(values[b] == 1 and b.bit_count() == size for b in cores)
    check((total, misses), (65535, 2048))
    return dict(families=total, shortest_misses=misses)


def r18():
    pool = {t for t in product(range(2), repeat=4)
            if all(t[x] <= t[y] for x, y in product(range(4), repeat=2) if x & y == x)}
    check(len(pool), 6)
    hidden = 0
    for a, b in product(subsets(pool), repeat=2):
        union = set(a + b)
        hidden += bool(union) and union != pool and all(set(col) == {0, 1} for col in zip(*union))
    fragile = sum(len(paths) > 1 and bool(reduce(and_, paths))
                  for paths in subsets(range(1, 8)))
    check((hidden, fragile), (1575, 30))
    return dict(hidden=hidden, fragile=fragile)


def r19():
    def cost(rows, local=False):
        edges = {i ^ j for (i, a), (j, b) in combinations(rows, 2) if a != b}
        if local:
            edges = {e for e in edges if e.bit_count() == 1}
        return min(s.bit_count() for s in range(8) if all(s & e for e in edges))

    gap = 0
    for table in product((-1, 0, 1), repeat=8):
        rows = [(i, v) for i, v in enumerate(table) if v >= 0]
        gap += cost(rows, True) < cost(rows)
    reasons = 0
    for domain in subsets(range(8)):
        rows = [(i, (i == 4, i & 6 == 6, i & 5 == 5)) for i in domain]
        reasons += cost(rows) > cost([(i, y[0]) for i, y in rows])
    check((gap, reasons), (628, 163))
    return dict(local_gap=gap, more_for_reasons=reasons)


def r20():
    # The world index is 2 * R + G. Hold V = H = 1 and I = 0.
    def image(mask):
        return {0 if not r else 2 if g else 1
                for r, g in product(range(2), repeat=2) if mask >> (2 * r + g) & 1}

    early = total = 0
    for lo, true, hi in product(range(16), repeat=3):
        if lo & ~true or true & ~hi:
            continue
        total += 1
        a, b, c = map(image, (lo, true, hi))
        check(a <= b <= c, True)
        early += a != c and {x == 1 for x in a} == {x == 1 for x in c}
    check((total, early), (256, 44))
    return dict(triples=total, bit_only=early)


def r21():
    rows = list(product(range(3), repeat=2))
    left = tuple(2 - c for c, e in rows)
    right = tuple(2 - max(c, e) for c, e in rows)
    perfect = [p for p in product(range(3), repeat=9)
               if all(x in (l, r) for x, l, r in zip(p, left, right))]
    mixed = left[:2] + right[2:3] + left[3:]
    check(mixed in perfect, True)
    scores = [sum(a == b for a, b in zip(mixed, t)) for t in (left, right)]
    shared = sum(x == a == b for x, a, b in zip(mixed, left, right))
    check((len(perfect), scores, shared), (8, [8, 7], 6))
    false = hidden = 0
    for a, b in product(range(256), repeat=2):
        # Dropping bit 2 matches i to both i and i xor 4.
        cross = ((a << 4) | (a >> 4)) & b
        false += bool(cross) and not (a & b)
        hidden += bool(cross and a & b)
    check((false, hidden), (4160, 54815))
    return dict(perfect=len(perfect), fixed_scores=scores, false=false, mixed_pairs=hidden)


def r22():
    def sizes(domain):
        for k in range(1, 5):
            # One bit per feasible input. Every required projection must be hit.
            edges = {sum(1 << x for x in domain if x & m == q)
                     for m in range(16) if m.bit_count() == k
                     for q in {x & m for x in domain}}
            for panel in subsets(domain):
                mask = sum(1 << x for x in panel)
                if all(e & mask for e in edges):
                    yield len(panel)
                    break

    full = list(sizes(range(16)))
    even = list(sizes([x for x in range(16) if x.bit_count() % 2 == 0]))
    check((full, even), ([2, 5, 8, 16], [2, 6, 8, 8]))
    check(any(not (a == 0 or b == 1) for a, b in [(0, 0), (1, 1)]), False)
    check([(a, b) for a, b in product(range(2), repeat=2) if not (a == 0 or b == 1)], [(1, 0)])
    return dict(full=full, even=even)


def rectangle_count(shape, labels):
    rows = list(product(*map(range, shape)))
    check(len(rows), len(labels))
    axes = [[sum(1 << i for i, row in enumerate(rows) if mask >> row[j] & 1)
             for mask in range(1, 1 << size)] for j, size in enumerate(shape)]
    targets = {y: sum(1 << i for i, v in enumerate(labels) if v == y) for y in set(labels)}
    clean = {y: [] for y in targets}
    for box in product(*axes):
        bits = reduce(and_, box)
        y = labels[(bits & -bits).bit_length() - 1]
        if not bits & ~targets[y]:
            clean[y].append(bits)
    count = 0
    for y, bits in clean.items():
        # Any pure box can grow to a maximal pure box without losing coverage.
        maximal = []
        for b in sorted(bits, key=int.bit_count, reverse=True):
            if not any(b & m == b for m in maximal):
                maximal.append(b)
        chosen = next(group for group in subsets(maximal) if reduce(or_, group, 0) == targets[y])
        for b in chosen:
            check(bool(b & ~reduce(or_, (m for m in chosen if m != b), 0)), True)
        count += len(chosen)
    return count


def r23():
    tables = data("tables.json", "ce1179154c619185ff18555273bf46f76945b81d459e862ea53b96b78ad3e5e7")
    shapes = dict(gift=(4, 2, 2, 2, 2), period=(4, 7), risk=(2,) * 5, safety=(2,) * 5,
                  fee=(2, 3, 3), road=(3, 2), stream=(3,) * 6)
    counts = {k: rectangle_count(s, tables[k]) for k, s in shapes.items()}
    check(list(counts.values()), [5, 6, 6, 6, 7, 2, 12])
    check(sum(map(len, tables.values())), 909)
    return counts


def r24():
    paths = [7, 5, 1, 6, 4, 0]
    groups = [{p for i, p in enumerate(paths) if mask >> i & 1} for mask in range(1, 64)]
    wider = 0
    for old, new in permutations(groups, 2):
        preserve, flat = [], []
        for update in range(8):
            keep = update ^ 7
            if {r & keep for r in old} == {r & keep for r in new}:
                preserve.append(update.bit_count())
            if {(a & keep) | (b & update) for a in old for b in new} == new:
                flat.append(update.bit_count())
        wider += min(flat) > min(preserve)
        if old == set(paths) and new == old - {5}:
            check((min(preserve), min(flat)), (1, 3))
    check(wider, 2452)
    return dict(wider=wider)


def r25():
    programs = data("roles.json", "df64533ec6a62d957f723eb48cad3ecfdccd7330e0b01d9a44b3a6ca0f89ea3f")
    totals = [0, 0]
    inconsistent = 0
    check(len(programs), 22)
    for i, (require, ban, grant, rules, expected) in enumerate(programs):
        worlds = [w for w in product(range(2), repeat=9)
                  if all(w[j] for j in require) and not any(w[j] for j in ban)
                  and all(w[head] or not all(w[j] for j in body) for body, head in rules)]
        totals[i >= 16] += len(worlds)
        inconsistent += not worlds
        status = []
        for j in range(9):
            possible = {w[j] for w in worlds}
            if not possible:
                status.append(4)
            elif possible == {1}:
                status.append(1)
            elif possible == {0}:
                status.append(2)
            else:
                status.append(3 if j in grant else 0)
        check(status, expected)
    check((totals, inconsistent), ([1336, 736], 2))
    return dict(models=totals, inconsistent=inconsistent)


def r26():
    mixed = multiple_only = total = 0
    for goal in range(1, 8):
        for parts in product(range(8), repeat=3):
            unions = [reduce(or_, (p for j, p in enumerate(parts) if mask >> j & 1), 0)
                      for mask in range(8)]
            covers = [s for s, u in enumerate(unions) if u == goal]
            cores = minimal(covers)
            # Removing any one selected part must uncover a bit.
            check(cores, [s for s in covers if all(unions[s ^ b] != goal
                                                   for b in (1, 2, 4) if b & s)])
            sizes = {s.bit_count() for s in cores}
            total += 1
            mixed += len(sizes) > 1
            multiple_only += bool(sizes) and 1 not in sizes
    check((total, mixed, multiple_only), (3584, 54, 282))
    return dict(total=total, mixed=mixed, multiple_only=multiple_only)


def main():
    rounds = dict(enumerate((r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26), 16))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--round", type=int, choices=rounds)
    selected = parser.parse_args().round
    for n, replay in rounds.items():
        if selected is None or selected == n:
            print(f"R{n} OK {json.dumps(replay(), sort_keys=True)}")


if __name__ == "__main__":
    main()
