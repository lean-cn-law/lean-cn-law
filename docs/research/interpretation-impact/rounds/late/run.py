"""Finite representative experiments, R27–R36. Python 3.10+."""

import argparse
from collections import Counter
from itertools import combinations, product


def check(actual, expected, label):
    if actual != expected:
        raise ValueError(f"{label}: expected {expected!r}, got {actual!r}")


def binary(n):
    return product((0, 1), repeat=n)


def completions(row):
    return product(*[(0, 1) if bit == -1 else (bit,) for bit in row])


def subsets(items):
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def project(row, keys):
    return tuple(row[i] for i in keys)


def r27():
    wide = {r for r in binary(6) if all(r[::2])}
    narrow = {r for r in wide if len(set(r[1::2])) == 1}
    for i in range(6):
        check({r[i] for r in wide}, {r[i] for r in narrow}, f"column {i}")
    missing = {sum(b << i for i, b in enumerate(r)) for r in wide - narrow}
    check(missing, {23, 29, 31, 53, 55, 61}, "omitted rows")
    check((len(wide), len(narrow)), (8, 2), "family sizes")
    return "8 -> 2 rows, identical marginals"


# Positive literals include already-negated conditions where appropriate.
WIDTHS = (5, 5, 6, 1, 6, 3)


def r28():
    rows = 0
    for n in WIDTHS:
        valid = {x + (int(all(x)),) for x in binary(n)}
        bad = (1,) * n + (0,)
        check(bad in valid, False, "conjunction")
        # Every smaller projection factors through a one-column deletion.
        for i in range(n + 1):
            keys = [j for j in range(n + 1) if i != j]
            check(project(bad, keys) in {project(x, keys) for x in valid},
                  True, f"hidden by deleting {i}")
        # Keep the SAME accumulator value between adjacent steps.
        for row in binary(n + 1):
            state = 1
            for bit in row[:-1]:
                state &= bit
            check(state == row[-1], row in valid, "fold")
        rows += len(valid)
    check(rows, 202, "valid rows")
    return "202 valid rows, all 6 false negatives evade proper projections"


def r29():
    costs = Counter()
    for n in WIDTHS:
        valid = [x + (int(all(x)),) for x in binary(n)]
        patterns = {keys: {project(x, keys) for x in valid}
                    for keys in subsets(range(n + 1))}
        retained = []
        for x in binary(n + 1):
            matches = [keys for keys, values in patterns.items()
                       if project(x, keys) not in values]
            if not matches:
                retained.append(x)
                continue
            best = min(matches, key=lambda keys: (len(keys), sum(1 << i for i in keys)))
            check(len(best), n + 1 if x[-1] == 0 else 2, f"minimum {x}")
            for i in best:
                weak = tuple(j for j in best if j != i)
                check(project(x, weak) in patterns[weak], True, "deletion witness")
            costs[len(best)] += 1
        check(retained, valid, "recovered table")
    check(costs, {2: 197, 4: 1, 6: 2, 7: 2}, "certificate lengths")
    return "202 shortest certificates, 202 rows retained"


def r30():
    rows = total = arcs = 0
    for n in WIDTHS:
        answers = {}
        for x in product((-1, 0, 1), repeat=n):
            full = list(completions(x))
            total += len(full)
            answers[x] = {all(t) for t in full}
            direct = {False} if 0 in x else ({True, False} if -1 in x else {True})
            check(answers[x], direct, "partial conjunction")
        rows += len(answers)
        for x, parent in answers.items():
            for i, bit in enumerate(x):
                if bit == -1:
                    left, right = (answers[x[:i] + (b,) + x[i + 1:]] for b in (0, 1))
                    check(left | right, parent, "refinement")
                    arcs += 2
    check((rows, total, arcs), (1974, 10308, 7508), "counts")
    return "1974 partial rows, 10308 completions, 7508 refinements"


def r31():
    records = {}
    for a, b, c, r, m, h, o in binary(7):
        if b <= a and o <= r:
            records[a, b, c, r, m, h, o] = (b and not c, r and m, h, o)
    check(len(records), 72, "domain")
    for j, required in enumerate(({1, 2}, set(), set(), {6})):
        for extra in subsets((1, 2, 6)):
            keys = (0, 3, 4, 5) + extra
            conflict = any(records[x][j] != records[y][j] and
                           project(x, keys) == project(y, keys)
                           for x, y in combinations(records, 2))
            check(not conflict, required.issubset(extra), f"target {j}, keys {keys}")
    return "72 feasible records, 32 identifiability checks"


def r32():
    # Version, direction, actor, basis, requested direction.
    rows = {(v, c, v, v, c) for v, c in binary(2)}
    for keys, count in [((), 16), ((0,), 8), ((1,), 8), ((0, 1), 4)]:
        joined = {x[:3] + y[3:] for x, y in product(rows, repeat=2)
                  if project(x, keys) == project(y, keys)}
        check((len(joined), rows <= joined), (count, True), f"join {keys}")
    for missing in rows:
        rest = rows - {missing}
        learned = {(v, c, p, b, r) for v, _, p, b, _ in rest for _, c, _, _, r in rest}
        check(learned, rows, "recombination after one deletion")
    return "16/8/8/4 joined rows, 4 omitted cells regenerated"


def r33():
    def route(x):
        a, b, c, r, loss, evidence = x
        if a == 0 or b == 0 or c == 1:
            return 1
        if -1 in (a, b, c):
            return 2
        if r == 0 or loss == 0:
            return 3
        if -1 in (r, loss):
            return 2
        return 5 if evidence == 1 else 4

    rows = {x: any(route(y) == 5 for y in completions(x))
            for x in product((-1, 0, 1), repeat=6) if route(x) == 2}
    check((len(rows), sum(rows.values())), (198, 62), "missing route")
    for keys in subsets(range(6)):
        yes = {project(x, keys) for x in rows if rows[x]}
        no = {project(x, keys) for x in rows if not rows[x]}
        check(yes.isdisjoint(no), {3, 4, 5}.issubset(keys), f"projection {keys}")
    return "198 missing, 62 reachable, 136 blocked, 64 field subsets"


def r34():
    counts = Counter()
    hidden = 0
    for x in product((-1, 0, 1), repeat=4):
        pairs = {(a and (not b or c or d), a and not b and not (c or d))
                 for a, b, c, d in completions(x)}
        changes = frozenset(a != b for a, b in pairs)
        counts[changes] += 1
        left, right = map(set, zip(*pairs))
        hidden += left == right and True in changes
    check(counts, {frozenset([False]): 33, frozenset([True]): 15,
                   frozenset([False, True]): 33}, "same-completion comparison")
    check(hidden, 9, "hidden flips")
    return "33 equal, 15 different, 33 mixed, 9 hidden flips"


def r35():
    def trees(row):
        if len(row) == 1:
            yield row[0]
        for i in range(1, len(row)):
            for left in trees(row[:i]):
                for right in trees(row[i:]):
                    yield left and not right

    facts = list(binary(4))
    functions = list(zip(*(trees(x) for x in facts)))
    check((len(functions), len(set(functions))), (5, 5), "parenthesizations")

    def separates(keys):
        return all(project(functions[0], keys) != project(f, keys) for f in functions[1:])

    minimum = next(len(k) for k in subsets(range(16)) if separates(k))
    check(minimum, 3, "minimum width for tree 0")
    check(separates((9, 10, 13)), True, "1001, 1010, 1101")
    return "5 trees, minimum 3 joint observations for tree 0"


def r36():
    # Each bit of a column denotes one model that answers yes.
    columns = set()
    for a, b, c, i, g in binary(5):
        common = a and b and c
        answers = (common and not (i or g), common and not g,
                   common and not i, common, a and c and not (i or g))
        columns.add(sum(bit << j for j, bit in enumerate(answers)))
    worlds = range(32)

    def supports(literals):
        result = {31}
        for literal in literals:
            result |= {q & literal for q in result}
        return result

    # A positive implication fails if a row satisfies all premises and denies the head.
    horn = {q & (31 ^ head) for q in supports(columns) for head in columns}
    signed = columns | {31 ^ c for c in columns}

    def classes(questions):
        return len({frozenset(q for q in questions if w & q) for w in worlds})

    check((classes(horn), classes(supports(signed))), (23, 32), "observable classes")
    questions = {31}
    width_counts = []
    for width in range(1, 4):
        questions |= {q & literal for q in questions for literal in signed}
        width_counts.append(classes(questions))
        isolated = all(1 << j in questions for j in range(5))
        check(isolated, width == 3, f"singletons at width {width}")
    check(2 ** 4 < len(worlds) <= 2 ** 5, True, "binary question budget")
    check(width_counts, [17, 30, 32], "classes by width")
    return "23 vs 32 classes, widths 1/2/3: 17/30/32, worst-case 5 binary questions"


ROUNDS = dict(enumerate((r27, r28, r29, r30, r31, r32, r33, r34, r35, r36), 27))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--round", type=int, choices=ROUNDS)
    args = parser.parse_args()
    for number, experiment in ROUNDS.items():
        if args.round is None or args.round == number:
            print(f"R{number} OK {experiment()}")


if __name__ == "__main__":
    main()
