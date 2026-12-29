"""Reconstruct expected rows from the pinned models and compare each action."""

from collections import Counter
import csv
from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
from statistics import median

DATA = Path(__file__).resolve().parent / "inputs"


def read(name):
    with (DATA / (name + ".tsv")).open(encoding="utf-8", newline="") as stream:
        return list(csv.reader(stream, delimiter="\t"))[1:]


def match(log, prefixes, rows):
    actual = [line for line in log.splitlines() if line.startswith(prefixes)]
    expected = ["|".join(map(str, row)) for row in rows]
    assert len(set(expected)) == len(expected) and sorted(actual) == sorted(expected), (
        len(actual), len(expected), sorted(set(actual) ^ set(expected))[:3]
    )


def cases(log):
    pairs, outputs = [], []
    for d, n, e in product(range(3), (0, 1, 7), range(3)):
        first = d if n else 0
        old, new = 10 * first + min(d, e), 10 * first + e
        pairs.append(["art30.pair", f"{d},{n},{e}", f"{old:02}", f"{new:02}"])
        outputs.append(("A", d, n, e, old, new, "HHCK" if old == new else "HHCC", int(old == new)))
    for d, x, y in product(range(3), repeat=3):
        value = 11 * min(d, max(x, y))
        outputs.append(("N", d, x, y, value, value))
    for delay in range(14):
        old, new = int(1 <= delay <= 11), int(2 <= delay <= 11)
        h, m = 24000, 24000 + delay
        pairs.append(["art82.month", f"{h},{m}", str(old), str(new)])
        outputs.append(("L", h, m, old, new, "HHCK" if old == new else "HHCC"))
    match(log, ("A|", "N|", "L|"), outputs)
    assert read("targets") == [[str(i)] + row for i, row in enumerate(pairs)]
    same = [a == b for _, _, a, b in pairs]
    assert [i for i, ok in enumerate(same) if not ok] == [1, 2, 4, 5, 7, 8, 11, 14, 17, 28]
    assert sum(a != b and ("2" == a[1]) == ("2" == b[1]) for _, _, a, b in pairs[:27]) == 3
    return same


def trace(log, same):
    invalid = {
        "issued": (), "renewed": (), "no_identity": (), "empty": (),
        "wrong_key": (0,), "swapped": (0, 1), "bad_old": (0,),
        "foreign_version": (40,), "source_replaced": (0,),
        **{k: range(41) for k in ("missing", "withdrawn", "replay", "tail")},
    }
    out = []
    data = read("events")
    assert len(invalid) == len(data) and set(invalid) == {event for event, _ in data}
    for event, actions in data:
        addressed = event not in ("no_identity", "empty")
        assert len(actions) == len(same)
        for i, eq in enumerate(same):
            valid = i not in invalid[event]
            action = "H" if not addressed else "K" if valid and eq else "C"
            assert action == actions[i], (event, i)
            out.append(("T", event, i, int(addressed), int(valid), int(eq), action))
    match(log, "T|", out)
    assert Counter(row[-1] for row in out) == {"C": 239, "K": 212, "H": 82}


def choose(identity, base, equal, extra, legacy=False):
    if not identity:
        return "H"
    if base and equal:
        return "K"
    return "D" if extra and (base or legacy) else "C"


def guard(log, same):
    out = []
    for i, b, eq, x in product((0, 1), repeat=4):
        fresh = choose(i, b, eq, x)
        for prior in "HKDC":
            ready = {"H": 1-i, "K": i*b*eq, "D": i*b*x, "C": i}[prior]
            keep = prior if ready else fresh
            out.append(("V", i, b, eq, x, prior, ready, keep, choose(i, b, eq, x, True), fresh))
    match(log, "V|", out)

    scenarios = {
        "missing_with_extra": (0, 0, 1), "revoked_with_extra": (0, 0, 1),
        "dual": (1, 1, 1), "original": (1, 1, 0),
        "revoked": (0, 0, 0), "revoked_at_use": (1, 0, 1),
    }
    rows = read("permission")
    assert len(rows) == len(scenarios) and {r[0] for r in rows} == set(scenarios)
    for name, old, now, extra, planned, at_use, fresh, failure, batches in rows:
        a, b, x = scenarios[name]
        assert [old, now, extra] == list(map(str, (a, b, x)))
        assert planned == "".join(choose(1, a, eq, x) for eq in same)
        assert fresh == "".join(choose(1, b, eq, x) for eq in same)
        assert at_use == "".join(
            p if p == "C" or (p == "K" and b and eq) or (p == "D" and b and x) else f
            for p, eq, f in zip(planned, same, fresh, strict=True)
        )
        assert at_use == fresh  # Only for these six rows.
        assert int(batches) == sum("C" in block for block in (at_use[:27], at_use[27:]))
        legacy = "".join(choose(1, a, eq, x, True) for eq in same)
        assert failure == (legacy if planned != legacy else "-" * 41)


def timings():
    # A frozen observation, not a local speed test. Keep input order and signs.
    assert sha256((DATA / "timing.tsv").read_bytes()).hexdigest() == (
        "03551d83c1c6f773f98802040001987c035d80ffc5668007c7b0a49352b72581"
    )
    rows = read("timing")
    assert len(rows) == 16
    for stage, count, wins in [("recapture", 4, 1), ("issued", 8, 7), ("withdrawn", 4, 2)]:
        delta, share = [], []
        for label, slot, first, *times in rows:
            if stage != label:
                continue
            assert int(slot) == len(delta) and first == ("full" if int(slot) % 2 else "partial")
            full, part, diff, full_call, part_call = map(int, times)
            assert full >= full_call > 0 and part >= part_call > 0 and diff == part - full
            delta.append(diff)
            share.append(Fraction(100 * full_call, full))
        assert len(delta) == count and sum(x < 0 for x in delta) == wins
        if stage == "issued":
            assert round(median(share), 3) == Fraction(346, 1000)
        print(f"Recorded {stage}: {wins}/{count} faster, median difference {median(delta)} ns")


def verify(logs):
    same = cases(logs["Probe"])
    trace(logs["Trace"], same)
    guard(logs["Guard"], same)
    print("Targets: 41, version differences: 10, event rows: 533, guard: 64, permission rows: 246")
    timings()
