"""Independent of engineer code: compare constant tables, the mathematical test
and the bounded Python complement operation against all joint-state masks."""

import collections
import gzip
import sys
from pathlib import Path

from build import lean
from independent import AGE, F2, function, load, receipt, save

if not __debug__:
    raise RuntimeError("Assertions required")


def suites():
    # 4 slots, all 2^15 suites of distinct nonempty subsets. Candidates range
    # over arbitrary sets of slots. Use complete bit vectors to check agreement.
    n = 4
    size = 1 << n
    accepts = [sum(1 << (s - 1) for s in range(1, size) if (s & a) == s) for a in range(size)]
    count = collections.Counter()
    for g, spec in enumerate(accepts):
        mins = 16
        for tests in range(1 << 15):
            agree = [a for a, vec in enumerate(accepts) if (vec ^ spec) & tests == 0]
            assert g in agree
            pos = 0
            neg = []
            for j in range(15):
                if tests >> j & 1:
                    if spec >> j & 1:
                        pos |= j + 1
                    else:
                        neg.append(j + 1)
            protected = all(
                any((m & ~pos) == 1 << i for m in neg) for i in range(n) if not g >> i & 1
            )
            naive = all(any((m & ~g) == 1 << i for m in neg) for i in range(n) if not g >> i & 1)
            assert all(a & ~g == 0 for a in agree) == protected
            assert all(g & ~a == 0 for a in agree) == (pos == g)
            exact = len(agree) == 1
            assert exact == (pos == g and naive)
            if exact:
                mins = min(mins, tests.bit_count())
            count["suites_x_reference"] += 1
            count["agreement_pairs"] += len(agree)
            count["safe"] += protected
            count["exact"] += exact
            count["naive_unsafe"] += naive and not protected
        assert mins == n - g.bit_count() + bool(g)
    assert count["naive_unsafe"] > 0
    return count


def check(out):
    _, trace = lean(["--run", "RegionCmd.lean"])
    (out / "decision-bits.tsv.gz").write_bytes(gzip.compress(trace.encode(), mtime=0))
    result = {}
    vectors = {}
    nt = 0
    for line in trace.splitlines():
        k, n, old, g, permit, v = line.split("\t")
        n, old, g, permit = map(int, (n, old, g, permit))
        assert (k, old, permit) not in vectors
        domain = AGE if k == "A" else F2
        ok = {i for i, w in enumerate(domain) if function(k, w) == old}
        assert len(domain) == n and sum(1 << x for x in ok) == g
        assert len(v) == 1 << n
        vectors[k, old, permit] = v
        # Independently fold verdicts by removing the lowest lit slot.
        expected = [True]
        for m in range(1, 1 << n):
            j = (m & -m).bit_length() - 1
            expected.append(expected[m ^ (1 << j)] and j in ok)
        assert v[0] == "0" and v.count("1") == permit * ((1 << len(ok)) - 1)
        for m, flag in enumerate(v):
            e = bool(permit and m and expected[m])
            assert (flag == "1") == e == bool(permit and m != 0 and (m & ~g) == 0)
        nt += len(v)
        if permit:
            # Remove exactly one admitted slot from a complete input. Count
            # cases in which this deletion changes an unsafe answer into a copy.
            single = sum(
                1
                for m, b in enumerate(v)
                if b == "0"
                for j in range(n)
                if (m >> j) & 1 and v[m ^ (1 << j)] == "1"
            )
            assert single == (n - len(ok)) * ((1 << len(ok)) - 1)
            # With arbitrary individual masks, group all approved slots in
            # one positive probe and test each rejected slot separately.
            probes = [1 << j for j in range(n) if j not in ok] + ([g] if g else [])
            agree = [
                a for a in range(1 << n) if all(((a & s) == s) == (v[s] == "1") for s in probes)
            ]
            assert agree == [g]
            result[k + str(old)] = dict(
                n=n,
                word=g,
                copy=v.count("1"),
                removed_one_unsafe=single,
                attaining_fixed_reference=probes,
            )
    assert len(vectors) == 14 and nt == 655424
    seen = collections.Counter()
    for _, k, _, _, old, _, m, action in load(out / "complete.json"):
        assert (vectors[k, old, 1][m] == "1") == (action == "copy")
        seen["handoff"] += 1
    for k, o, _, action, m, _, _ in load(out / "partial.json"):
        assert (vectors[k, o, 1][m] == "1") == (action == "copy")
        seen["partial"] += 1
    assert (seen["handoff"], seen["partial"]) == (5248, 1233)
    loss = receipt()["omission"]
    assert (
        vectors["J", 1, 1][loss["complete"]] == "0"
        and vectors["J", 1, 1][loss["incorrect"]] == "1"
    )
    counts = suites()
    res = dict(tables=result, all_masks=nt, comparison=seen, black_box=counts)
    save(out, "regions.json", res)
    print("Region PASS", nt, seen, counts)


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
