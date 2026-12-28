"""Score refinements on exactly the frozen rows, with no change in domain."""

import gzip
import sys
from collections import Counter, defaultdict
from pathlib import Path

from build import lean
from independent import save, sha


def narrow(out):
    old = [
        gzip.decompress((out / (x + ".tsv.gz")).read_bytes()).decode().splitlines()
        for x in ("plan", "inc", "ref")
    ]

    def take(name, phase):
        _, data = lean(["--run", "ReverseGrid.lean", phase])
        f = out / f"{name}.tsv.gz"
        f.write_bytes(gzip.compress(data.encode(), mtime=0))
        return data.splitlines(), sha(f.read_bytes())

    plan, phash = take("reverse-plan", "plan")
    inc, ihash = take("reverse-inc", "inc")
    assert sha((out / "reverse-plan.tsv.gz").read_bytes()) == phash
    assert len(plan) == len(inc) == 9801 + 63504
    p, z, r = [src[-len(plan) :] for src in old]
    stats = defaultdict(Counter)
    for plan1, inc1, plan0, inc0, ref in zip(plan, inc, p, z, r, strict=True):
        a, b, c, d, e = [s.split("\t") for s in (plan1, inc1, plan0, inc0, ref)]
        assert a[:3] == b[:3] == c[:3] == d[:3] == e[:3] and a[3] == c[3]
        assert b[3] == d[3] == e[3]
        assert int(a[-1]) == (a[3] == e[3]) and int(b[-1]) == (a[3] != e[3])
        assert int(a[-1]) >= int(c[-1])
        stat = stats[a[0]]
        stat["count"] += 1
        stat["calls"] += int(b[-1])
        stat["reused"] += int(a[-1])
        stat["additional_discharge"] += int(a[-1]) - int(c[-1])
    print("reverse", dict(stats))
    assert stats["D"]["additional_discharge"] == 2752 and stats["W"]["additional_discharge"] == 18
    save(out, "narrow.json", dict(stats=stats, plan=phash, incremental=ihash))


if __name__ == "__main__":
    narrow(Path(sys.argv[1]).resolve())
