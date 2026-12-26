"""Finite public replays for rounds 1–15. Standard library only."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations, product


def check(actual, expected, context):
    if actual != expected:
        raise ValueError(f"{context}: expected {expected!r}, got {actual!r}")


def r01():
    # Physical/cash benefits fixed absent. Vary two further benefits.
    rows = [(0, a, a | b, a & b) for a, b in product(range(2), repeat=2)]
    traces = list(zip(*rows))
    check(len(set(traces[:3])), 3, "old distinct traces")
    check(all(d in (a, b, c) for a, b, c, d in rows), True, "pointwise")
    check(traces[3] in traces[:3], False, "uniform witness")
    check(traces[3][:-1], traces[0][:-1], "fourth input needed")
    return "3 distinct old traces, 4 pointwise matches, 0 uniform matches"


def r02():
    def outputs(bits):
        m, r, v, c, w, n, a, p = bits
        base = m and c and not w
        return (m and r and v, base and not n, base and v,
                base and a and p, base and a)

    def label(column):
        return "1" if all(column) else "?" if any(column) else "0"

    digest = sha256()
    for partial in product("01?", repeat=8):
        choices = [range(2) if c == "?" else (int(c),) for c in partial]
        columns = zip(*(outputs(x) for x in product(*choices)))
        row = "".join(partial) + "".join(map(label, columns))
        digest.update((row + "\n").encode("ascii"))
    check(digest.hexdigest(), "812fb30c160dc8785e2153ec3527ea760ed309c42e1be3a2549f8d702f2a879b",
          "ordered 6561 × 5 replay")
    check(outputs((1, 0, 0, 1, 0, 1, 1, 0))[-2:], (False, True), "omit approval")
    return "6561 rows, 32805 cells, ordered SHA-256 matched"


def r03():
    counts = Counter()
    for a, b, c, d, e, f, g, h, u, v, w in product(range(2), repeat=11):
        ordinary = a and (b or c) or d and e and f and (g or h) or u or v or w

        def outcome(special, strength):
            if special and strength < 2:
                return "must"
            return "may" if ordinary and strength == 0 else "review"

        for s, k in product(range(2), range(3)):
            y = outcome(s, k)
            counts[y] += 1
            counts["merge"] += y != outcome(s, 2 if k == 1 else k)
            counts["ignore"] += y != outcome(s, 0 if k == 1 else k)
    check(dict(counts), dict(must=4096, may=1903, review=6289, merge=2048, ignore=1903),
          "evidence strengths")
    return dict(counts)


def defence(active, attacks):
    """Sets are bit masks. attacks[i] lists targets of i."""
    hit = []
    for group in range(1 << len(attacks)):
        targets = 0
        for i, row in enumerate(attacks):
            if group & active & (1 << i):
                targets |= row
        hit.append(active & targets)
    defended = [active & ~hit[active & ~targets] for targets in hit]
    return hit, defended


def r04():
    counts = []
    for n in range(5):
        full = (1 << n) - 1
        gaps = 0
        for active in range(full + 1) if n < 4 else (full,):
            for attacks in product(range(full + 1), repeat=n):
                hit, step = defence(active, attacks)
                g = 0
                for _ in range((n + 1) // 2):
                    g = step[g]
                check(step[g], g, "grounded fixed point")
                check(g & hit[g], 0, "grounded conflict")
                gap = bool(active & ~(g | hit[g]))
                check(gap, sum(x == y for x, y in enumerate(step)) > 1, "undecided")
                gaps += gap
        counts.append(gaps)
    check(counts, [0, 1, 27, 2245, 59255], "undecided by size")
    # Self-attack has a second fixed point, but it contains a conflict.
    hit, step = defence(1, [1])
    check((step, hit[1]), ([0, 1], 1), "self attack")
    return counts


def r05():
    attacks = [0] * 6
    for i, j in [(3, 0), (4, 3), (5, 3), (1, 4), (4, 1), (2, 5), (5, 2)]:
        attacks[i] |= 1 << j
    hit, step = defence(63, attacks)
    complete = [s for s in range(64) if step[s] == s and not s & hit[s]]
    counts = [sum(s & t == t for s in complete) for t in (3, 5, 6, 7)]
    check((len(complete), counts), (9, [1, 1, 1, 0]), "three targets")
    return counts


def r06():
    # m = missing, u = unavailable, x = conflict. Amounts in integer cents.
    opts = ("m", "u", "x", "9000", "12000")
    states = {}
    for key in product(opts, opts, ("u", "10000"), opts):
        a, b, extra, cap = key
        i, v = next((i, v) for i, v in enumerate((a, b, extra, "11000")) if v != "u")
        basis = (i, v) if v.isdigit() else v
        if "x" in (v, cap):
            amount = "x"
        elif "m" in (v, cap):
            amount = "m"
        else:
            amount = int(v) if cap == "u" else min(int(v), int(cap))
        states[key] = basis, cap, amount

    def successors(key):
        for j in (0, 1, 3):
            if key[j] == "m":
                for z in opts[1:]:
                    yield (j, z), key[:j] + (z,) + key[j+1:]

    profiles = {k: (v, tuple(i for i, x in enumerate(k) if x == "m")) for k, v in states.items()}
    stages = [states, profiles]
    for _ in range(3):
        profiles = {k: (profiles[k], tuple((a, profiles[j]) for a, j in successors(k)))
                    for k in states}
        stages.append(profiles)
    counts = [len(set(s.values())) for s in stages]
    check(counts, [40, 65, 90, 95, 95], "state partitions")
    x, y = ("m", "m", "u", "u"), ("m", "m", "10000", "u")
    check([s[x] == s[y] for s in stages], [True, True, True, False, False], "two edits")
    check([states["u", "u", k[2], "u"][-1] for k in (x, y)], [11000, 10000], "amounts")
    return counts


def r07():
    traces = ["100", "010", "001", "011", "101", "110"]
    for t in traces:
        others = [u for u in traces if u != t]
        width = next(k for k in range(1, 4) for panel in combinations(range(3), k)
                     if all(any(t[i] != u[i] for i in panel) for u in others))
        check(width, 2, t)
    # A set bit marks a candidate matching the majority on this row.
    sets = []
    for row in product(range(2), repeat=6):
        answer = sum(row[:3]) >= 2
        sets.append(sum(1 << i for i, v in enumerate(row) if v == answer))
    counts = (sum(not a & b for a, b in combinations(sets, 2)),
              sum(not a & b & c for a, b, c in combinations(sets, 3)))
    check(counts, (0, 2744), "no common majority witness")
    return counts


def r08():
    counts = Counter()
    for p, y in product(range(61), repeat=2):
        quorum = 3*p >= 120
        approved = 3*y >= 120
        original = quorum and approved
        counts["raw"] += original != approved
        if y <= p:
            counts["feasible"] += 1
            check(original, approved, (p, y))
            counts["changed"] += original != (quorum and 3*y >= 2*p)
    check(dict(counts), dict(raw=840, feasible=1891, changed=133), "voting domain")
    return dict(counts)


def subsets(items):
    items = tuple(items)
    for k in range(len(items) + 1):
        for group in combinations(items, k):
            yield frozenset(group)


def r09():
    def image(pairs):
        return {x == y for x, y in pairs}

    exact = 0
    for upper in subsets(product(range(2), repeat=2)):
        for lower in subsets(upper):
            images = [image(lower | extra) for extra in subsets(upper - lower)]
            invariant = all(v == image(lower) for v in images)
            check(invariant, image(lower) == image(upper), "full interval")
            check(all(v == {True} for v in images), bool(lower) and all(image(upper)),
                  "unique unchanged")
            exact += invariant
    check(image({(0, 0), (0, 1)}), {False, True}, "exact can be ambiguous")
    for domain in ({0, 1, 2}, {0, 2}):
        check((True, False) in {(x >= 1, x >= 2) for x in domain},
              1 in domain, "feasible threshold")
    check(exact, 36, "stable intervals")
    return f"{exact} stable images among 81 intervals"


def r10():
    def rule(x, alt):
        if not 3 <= x <= 8:
            return True
        if 5 <= x <= 6:
            return alt or x != 6
        return False

    points = range(10)
    cuts = (3, 5, 6, 7, 9)
    for domain in subsets(points):
        reps = {}
        for x in sorted(domain):
            reps.setdefault(sum(x >= c for c in cuts), x)
        def pairs(xs):
            return {(rule(x, False), rule(x, True)) for x in xs}
        check(pairs(domain), pairs(reps.values()), "sparse threshold representatives")
    check([x for x in points if rule(x, False) != rule(x, True)], [6], "priority")
    check([max(3*p, 50000) for p in (16666, 16667, 16668)], [50000, 50001, 50004],
          "amount within bracket")
    return "1024 domains, priority flip at 6"

def r11():
    # A and B have different reasons but the same answer. U blocks fallback.
    def first(block):
        return next((r for r in block if r is not None), None)

    def answer(value):
        return "A" if value == "B" else value

    changed = reasons = missed = 0
    for p, a, b, c, d, z in product((None, "U", "A", "B", "C"), repeat=6):
        old = first((p, a, b, c, d, z))
        new = first((p, c, d, a, b, z))
        l, r = first((a, b)), first((c, d))
        check(old != new, p is None and None not in (l, r) and l != r, "swap")
        diff = answer(old) != answer(new)
        changed += diff
        reasons += old != new and not diff
        winners = {answer(first((p,) + order + (z,))) for order in permutations((a, b, c, d))}
        missed += not diff and len(winners) > 1
    same = lost = 0
    for old, new in product(product((None, True, False), repeat=3), repeat=2):
        values = set(old) - {None}
        if values and values == set(new) - {None}:
            same += 1
            lost += any(x is not None and x != y for x, y in zip(old, new))
    check((changed, reasons, missed, same, lost), (1800, 360, 770, 242, 180), "priority")
    return changed, reasons, missed, same, lost


def r12():
    arcs = list(combinations(range(4), 2))
    worlds = tests = allowed = 0
    for edges, seed in product(subsets(arcs), range(16)):
        def step(mask):
            out = seed
            for i, j in edges:
                if mask & (1 << i):
                    out |= 1 << j
            return out

        legal = [d for d in range(16) if not d & ~step(d)]
        worlds += len(legal)
        for tested in range(16):
            may = 0
            for d in legal:
                if not d & tested:
                    may |= d
                # A skipped bit must be fixed by all earlier observed bits.
                online = all(not (d ^ e) & (1 << j)
                             for j in range(4) if not tested & (1 << j)
                             for e in legal if not (d ^ e) & tested & ((1 << j) - 1))
                check(online, not step(d) & ~tested, "minimal online check")
                tests += 1
                allowed += online
            reach = 0
            for _ in range(4):
                reach = step(reach) & ~tested
            check(reach, may, "cut at certified stable nodes")
    check((worlds, tests, allowed), (7035, 112560, 16384), "DAG")
    return worlds, tests, allowed


def r13():
    states = range(8)
    mono = [f for f in range(256) if all((f >> x & 1) <= (f >> (x | (1 << i)) & 1)
                                        for x in states for i in range(3))]
    check(len(mono), 20, "monotone gates")
    values = {}
    for gates in product(mono, repeat=3):
        table = [sum((f >> x & 1) << j for j, f in enumerate(gates)) for x in states]
        least = table[table[table[0]]]
        check(table[least], least, "fixed point")
        check(all(not least & ~x for x in states if table[x] == x), True, "least")
        values[gates] = table, least
    trials = stale = changed = 0
    for gates, (_, x) in values.items():
        for j, f in product(range(3), mono):
            if f == gates[j]:
                continue
            table, y = values[gates[:j] + (f,) + gates[j+1:]]
            trials += 1
            changed += x != y
            stale += table[x] == x and x != y
    check((trials, changed, stale), (456000, 60810, 18732), "fixed but stale")
    return trials, changed, stale


def r14():
    # Row i encodes (x, y) as x + 2y. Truth tables are four-bit integers.
    lost = hidden = 0
    for f, old, new in product(range(16), repeat=3):
        outer = {i for i in range(4) if i % 2 == (f >> i & 1)}
        before = {i for i in range(4) if i // 2 == (old >> i & 1)}
        after = {i for i in range(4) if i // 2 == (new >> i & 1)}
        full = outer & after
        cached = (outer & before) & after
        check(cached == full, full <= before, "interface coverage")
        lost += cached != full
        hidden += cached != full and {i % 2 for i in cached} == {i % 2 for i in full}
    check((lost, hidden), (1695, 200), "reusing old solutions")

    anti = [f for f in range(256) if all((f >> x & 1) >= (f >> y & 1)
                                         for x, y in product(range(8), repeat=2) if x & y == x)]
    counts = Counter()
    for gates in product(anti, repeat=3):
        table = [sum((f >> x & 1) << j for j, f in enumerate(gates)) for x in range(8)]
        low = 0
        for _ in range(3):
            low = table[table[low]]
        high = table[low]
        fixed = [i for i, v in enumerate(table) if i == v]
        check(table[high], low, "two-step fixed point")
        check(all(low & i == low and high & i == i for i in fixed), True, "bounds")
        counts[low == high, len(fixed)] += 1
    check(dict(counts), {(True, 1): 596, (False, 0): 5161, (False, 1): 2058,
                         (False, 2): 183, (False, 3): 2}, "antitone bounds")
    return lost, hidden, sum(counts.values())


def r15():
    def b(x):
        registered, lives, divorced, hardship, short, high = x
        if not registered:
            return 2 if lives else 1
        if not divorced:
            return 4
        if not lives or hardship:
            return 1
        return 2 if short and high else 3

    def n(x):
        if any(x[:4]):
            return 2 if x[5] and x[6] else 0
        return x[4]

    def f(x):
        stage, cause, harm = x
        if cause == 0:
            return 1 + stage, 3 - stage
        if cause == 3:
            return 0, 0
        return 3, (0, 4, 5)[harm]

    tables = [
        ("B", (2,)*6, b, (144, 9, 5)),
        ("N", (2,)*7, n, (301, 105, 3)),
        ("N-yes", (2,)*7, lambda x: n(x) == 1, (144, 104, 0)),
        ("F-form", (2, 4, 3), lambda x: f(x)[0], (30, 0, 0)),
        ("F-rule", (2, 4, 3), lambda x: f(x)[1], (42, 0, 0)),
        ("F-joint", (2, 4, 3), f, (42, 0, 0)),
    ]
    total = ties = gaps = 0
    for name, sizes, fn, expected in tables:
        rows = list(product(*(range(k) for k in sizes)))
        solutions = {x: [] for x in rows}
        for fields in subsets(range(len(sizes))):
            groups = {}
            for x in rows:
                key = tuple(x[i] for i in fields)
                groups.setdefault(key, set()).add(fn(x))
            for x in rows:
                if len(groups[tuple(x[i] for i in fields)]) == 1:
                    solutions[x].append(fields)
        cost = tied = nonmin = 0
        for x, certs in solutions.items():
            cheapest = min(map(len, certs))
            minimal = {s for s in certs if not any(t < s for t in certs)}
            if name == "N" and not any(x):
                check(minimal, {frozenset(s) for s in ((4, 5), (4, 6), range(5))},
                      "two cheap alternatives and an irreducible five")
            cost += cheapest
            tied += sum(len(s) == cheapest for s in minimal) > 1
            nonmin += any(len(s) > cheapest for s in minimal)
        check((cost, tied, nonmin), expected, name)
        total += len(rows)
        ties += tied
        gaps += nonmin
    check((total, ties, gaps), (392, 218, 8), "certificate costs")
    return total, ties, gaps


ROUNDS = (r01, r02, r03, r04, r05, r06, r07, r08, r09, r10, r11, r12, r13, r14, r15)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--round", type=int, choices=range(1, len(ROUNDS) + 1))
    args = parser.parse_args()
    for number, replay in enumerate(ROUNDS, 1):
        if args.round is None or number == args.round:
            print(f"R{number:02d} OK {replay()}")
