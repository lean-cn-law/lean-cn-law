"""Independent finite oracles and cross-checks. Does not import the engineering program."""

import gzip
import hashlib
import json
import sys
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")
ROOT = Path(__file__).resolve().parent


def sha(data):
    return hashlib.sha256(data).hexdigest()


def save(out, name, x):
    (out / name).write_text(
        json.dumps(x, indent=2, ensure_ascii=False, sort_keys=True) + "\n", encoding="utf8"
    )


def receipt():
    return load(ROOT / "inputs/comparison.json")


def rows_hash(rows):
    # The workbench sorts by address. Row order is immaterial, multiplicity matters.
    return sha(json.dumps(sorted(rows), ensure_ascii=True, separators=(",", ":")).encode())


def load(p):
    return json.loads(p.read_bytes())


def bits(s):
    return "".join(map(str, s))


def food(t):
    n, p, q, k, x = t
    assert p + q == 1
    if not n or x:
        return 0
    return 2 if p else k


F2 = [s for s in product(range(2), repeat=5) if s[1] != s[2]]
AGE = list(product(range(2), repeat=2))


def function(k, s):
    if k == "A":
        return int(sum(s) == 2)
    return int(food(s) > 0) if k == "F" else food(s)


def gate_age(f):
    y = f["years"]
    t = f["conduct"]
    h = f["harm"]
    cutoff = 16 if t == "other" or (t == "intentionalInjury" and h == "other") else 14
    amended = (
        12
        if t in {"intentionalHomicide", "intentionalInjury"}
        and h in {"death", "serious11"}
        and f["egregious"]
        and f["approved"]
        else cutoff
    )
    return int(y < cutoff), int(y < amended)


def adm(row):
    years, (a, b) = row
    if years <= 13 or "absent" in (a, b):
        return 0
    if years <= 17:
        return 1
    if "impaired" in (a, b):
        return 2
    return 3 if a == "lucid" else 4


states = [("other", "-"), ("lucid", "-")] + list(
    product(("absent", "impaired", "intact"), repeat=2)
)
people = list(product([0, 9, 11, 13, 14, 17, 18, 19, 70], states))
items = ["nm", (1, None), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)]


def work(row):
    c, r, s, _, item = row
    if not all((c, r)):
        return 0
    if s != 1:
        return {None: 3, 0: 2}[s]
    if item == "nm":
        return 1
    bill, paid = item
    return 4 if paid is None or paid > bill else 5 + bill + paid * 2


files = list(product((0, 1), (0, 1), (None, 0, 1), (None, 0, 1), items))
bases = [0, 1, 220, 2800, 9999, 10000, 10001, 10120, 20000, 51600, 900000, 2209700]


def grid():
    from reference import grid as make_grid
    from reference import ref

    matched = ["id\told\tnew"]
    for i, f in enumerate(make_grid(), start=1):
        x, y = gate_age(f)
        assert f["id"] == f"R{i:04}" and (x, y) == (ref(f, False), ref(f, True))
        matched.append(f"R{i:04}\t{x}\t{y}")
        for g0, g1 in AGE:
            yield "A", i, 2 * g0 + g1, (x, g0), (y, g1), f"R{i:04}{g0}{g1}"
    assert (
        sha(("\n".join(matched) + "\n").encode())
        == "cf88ddb5b57e115a683e22265e5caadafec0f62165f59daaaeb17bf53696aac9"
    )
    for i, s in enumerate(F2):
        for q in (0, 1):
            t = (s[0], q, 1 - q, s[3], s[4])
            for k in ("F", "J"):
                yield k, i, q, s, t, f"{k}{i:02}{q}"
    for i, j in product(bases, repeat=2):
        yield "P", i, j, i, j, None
    for k, states1 in [("D", people), ("W", files)]:
        for i, j in product(range(len(states1)), repeat=2):
            yield k, i, j, states1[i], states1[j], None


def oracle(k, x):
    if k == "P":
        return 10 * max(10000, x)
    if k == "D":
        return adm(x)
    if k == "W":
        return work(x)
    return function(k, x)


def judge(out, ext):
    g = load(out / "trials.json")

    def rd(k):
        dat = (out / (k + ".tsv.gz")).read_bytes()
        assert sha(dat) == g[k]["sha256"]
        raw = gzip.decompress(dat)
        assert sha(raw) == g[k]["text"]
        for line in raw.decode().splitlines():
            t = line.split("\t")
            yield (t[0], *map(int, t[1:]))

    projected = []
    counts = defaultdict(Counter)
    examples = {}
    bygroup = defaultdict(Counter)
    for (k, i, j, s, t, address), p, z, r in zip(
        grid(), rd("plan"), rd("inc"), rd("ref"), strict=True
    ):
        assert p[:3] == z[:3] == r[:3] == (k, i, j)
        old, copy = p[3:]
        chosen, call = z[3:]
        new = r[3]
        assert old == oracle(k, s) and new == oracle(k, t) and chosen == new
        assert copy in (0, 1) and call + copy == 1 and not (copy and old != new)
        c = counts[k]
        c["rows"] += 1
        c["changes"] += old != new
        c["copies"] += copy
        c["calls"] += call
        c["unnecessary_ex_post"] += call and old == new
        if call and old == new:
            examples.setdefault(k, [i, j, s, t, new])
        if address:
            assert copy == (old == new)
            projected.append(
                [
                    address,
                    k,
                    bits(s),
                    bits(t),
                    old,
                    new,
                    1 << (AGE if k == "A" else F2).index(t),
                    "copy" if copy else "call:counterexample",
                ]
            )
            c["external_only_missed"] += old != new and s[0] == t[0]
            c["external_only_false_alarm"] += old == new and s[0] != t[0]
            if k == "A":
                bygroup[bits((s[1], t[1]))].update({"copied": copy, "called": call})
    assert len(projected) == len({x[0] for x in projected}) == 5248
    assert rows_hash(projected) == ext["observation_sha256"]
    save(out, "complete.json", projected)
    assert (counts["A"]["external_only_missed"], counts["A"]["external_only_false_alarm"]) == (
        1392,
        16,
    )
    assert [counts[k]["calls"] for k in "AFJ"] == [1408, 2, 4]
    assert counts["P"]["unnecessary_ex_post"] == 0
    assert sum(c["rows"] for c in counts.values()) == 78697
    assert len(set(map(work, files))) == len(
        set((r if r < 5 else (f[-1][1], f[-1][0] - f[-1][1])) for f in files for r in [work(f)])
    )
    save(
        out,
        "cross.json",
        dict(
            totals=counts,
            age_pairs=bygroup,
            matched_projections=len(projected),
            conservative_examples=examples,
            work_values=sorted(set(map(work, files))),
            admin_values=sorted(set(map(adm, people))),
        ),
    )
    print("independent", dict(counts))


def timing(out, ext):
    q = ext["queue"]
    assert q["queued"] == q["rejected"] == q["reopen"] == q["unlinked"] == 5248
    assert q["uncompiled"] == ["before", "after"]
    traces = ext["paired_measurements_ns"]
    assert len(traces) == 12
    order = Counter(row["first"] for row in traces)
    obs = {}
    assert order == {"full": 6, "cert": 6}
    for k in ("wall", "core", "solver", "decide", "execute"):
        series = [[s[m][k] for s in traces] for m in ["full", "cert"]]
        d = [y - x for x, y in zip(*series, strict=True)]

        # twice the median, in ns. No rounding of the critical thresholds.
        def mid(lst):
            ordered = sorted(lst)
            return ordered[5] + ordered[6]

        obs[k] = dict(
            twice_median_ns=list(map(mid, series)),
            twice_delta_ns=mid(d),
            min_ns=min(d),
            max_ns=max(d),
            slower=sum(1 for v in d if v > 0),
            deltas_ns=d,
            critical_extra_ns_all_pairs_if_uniform=max(d) // 3834 + 1,
            critical_extra_ns_median_if_uniform=mid(d) // 7668 + 1,
        )
        if k in ("wall", "core", "solver"):
            print(k, "2*median", mid(d), "min/max", min(d), max(d))
    save(
        out,
        "timing.json",
        dict(
            items=obs,
            pairs=len(traces),
            saved=3834,
            queue_checks={
                k: q[k]
                for k in ["inbox", "queued", "unlinked", "reopen", "rejected", "uncompiled"]
            },
        ),
    )


if __name__ == "__main__":
    dest = Path(sys.argv[1]).resolve()
    source = receipt()
    judge(dest, source)
    timing(dest, source)
