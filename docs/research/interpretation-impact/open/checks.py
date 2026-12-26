"""Independent finite oracles for the test-family and repair theorems."""

from itertools import product


def subset(a, b):
    return a & b == a


def members(mask, size=8):
    return [i for i in range(size) if mask >> i & 1]


def required(domain, n):
    """One witnessing seed per indispensable row, keeping ALL minimal rows."""
    seeds = {}
    for w in domain:
        for seed in range(8):
            if seed.bit_count() > n or not subset(seed, w):
                continue
            if not any(u != w and subset(seed, u) and subset(u, w) for u in domain):
                seeds[w] = seed
                break
    return seeds


def counterexample(w, seed, d, b, tests):
    # The source requires the prefix. The target accepts a feature outside
    # w or the absence of a suffix feature. The gap lies inside [seed, w].
    prefix = sum(1 << i for i in members(seed, 3)[:d])
    suffix = seed ^ prefix
    assert prefix.bit_count() <= d and suffix.bit_count() <= b

    def gap(v):
        source = subset(prefix, v)
        guard = not subset(v, w) or not subset(suffix, v)
        return source and not guard

    assert gap(w) and not any(map(gap, tests))


def verify_grid(grid, n):
    passed = failed = rebuilt = too_large = total = 0
    for dm in range(256):
        domain = members(dm)
        seeds = required(domain, n)
        too_large += any(w.bit_count() > n for w in seeds)
        total += len(seeds)
        for fm in range(256):
            if not subset(fm, dm):
                continue
            tests = members(fm)
            missing = [w for w in seeds if w not in tests]
            assert grid[dm, fm][n] == str(int(not missing)), (dm, fm, n)
            if not missing:
                passed += 1
                continue
            failed += 1
            w = missing[0]
            for d in range(n + 1):
                counterexample(w, seeds[w], d, n - d, tests)
                rebuilt += 1
    return dict(n=n, pass_count=passed, fail_count=failed,
                reconstructed_counterexamples=rebuilt, too_large_domains=too_large,
                required_rows_sum=total)


def cube(lines):
    partial, grid = {}, {}
    for line in lines.splitlines():
        if line.startswith("partial,"):
            _, bits, *answers = line.split(",")
            assert bits not in partial
            partial[bits] = answers
        else:
            dm, fm, vector = line.split(",")
            key = int(dm), int(fm)
            assert key not in grid and len(vector) == 4
            grid[key] = vector
    assert len(grid) == 3 ** 8 and len(partial) == 27

    def direct(bits):
        return "no" if "0" in bits else "unknown" if "?" in bits else "yes"

    for bits in product("01?", repeat=3):
        bits = "".join(bits)
        assert partial[bits] == [direct(bits[:i] + bits[i+1:]) for i in (3, 0, 1, 2)]
    return partial, [verify_grid(grid, n) for n in range(4)]


def repairs():
    """Post-reveal. Compare all allowed functions on a three-element domain."""
    stats = dict(preorders=0, problems=0, inconsistent=0, fixed=0, ambiguous=0)
    points = range(3)
    for mask in range(512):
        def le(i, j):
            return bool(mask & (1 << (3 * i + j)))

        if not all(le(i, i) for i in points):
            continue
        if any(le(i, j) and le(j, k) and not le(i, k)
               for i, j, k in product(points, repeat=3)):
            continue
        stats["preorders"] += 1
        monotone = [f for f in range(8) if all(not le(i, j) or subset(1 << j, f)
                    for i in members(f, 3) for j in points)]
        for residual, pos, neg in product(range(8), repeat=3):
            if pos & neg or not subset(pos | neg, residual):
                continue
            stats["problems"] += 1
            family = [f for f in monotone if subset(pos, f) and not (neg & f)]
            p, q = members(pos, 3), members(neg, 3)
            feasible = not any(le(i, j) for i in p for j in q)
            assert feasible == bool(family)
            if not feasible:
                stats["inconsistent"] += 1
                continue
            lo = sum(1 << j for j in points if any(le(i, j) for i in p))
            hi = sum(1 << i for i in points if not any(le(i, j) for j in q))
            assert lo in family and hi in family
            assert all(subset(lo, f) and subset(f, hi) for f in family)
            agree = len({residual & f for f in family}) == 1
            assert agree == subset(residual & hi, lo)
            if mask == 0b100010001:  # equality
                assert agree == (residual == pos | neg)
            stats["fixed" if agree else "ambiguous"] += 1
    return stats
