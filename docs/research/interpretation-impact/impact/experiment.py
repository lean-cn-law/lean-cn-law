"""Rebuild two isolated trees. The workbench is independently tested by engineering."""

import json
import os
import subprocess as sp
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
sys.path.insert(1, str(ROOT / "scripts"))
import lean_replay_graph as ir  # noqa: E402 - use the isolated copy under -I
from reference import grid, ref  # noqa: E402 - use the isolated copy under -I

if not __debug__:
    raise RuntimeError("Assertions required")


def fmt(o):
    return json.dumps(o, ensure_ascii=False, sort_keys=True, indent=2) + "\n"


def put(f, s):
    if f.exists():
        assert f.read_bytes() == s.encode(), f
    else:
        f.write_bytes(s.encode())


common = [
    "CnLaw/Semantics/Criminal/Sentencing/FixedTermCombination",
    "CnLaw/Semantics/Criminal/GeneralProvisions/Applicability",
    "CnLaw/Impact/Scope",
]
roots = ["C19External", "C38External", "C19Direct", "C38Direct"]
mods = common + ["CnLaw/Impact/" + n for n in ["Rule", *roots]]


def stage(rs, after, origin):
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)
        env = dict(os.environ, LEAN_PATH=d, LEAN_NUM_THREADS="2")

        def run(*cmd, data=b""):
            p = sp.run(
                cmd, cwd=d, env=env, input=data, stdout=sp.PIPE, stderr=sp.PIPE, timeout=100
            )
            if p.returncode:
                print(p.stderr.decode(), p.stdout.decode()[:1500])
                p.check_returncode()
            assert not p.stderr and b"warning:" not in p.stdout and b"error:" not in p.stdout, (
                p.stderr,
                p.stdout[:1200],
            )
            return p.stdout.decode("utf8")

        version = run("lean", "--version").strip()
        assert "version 4.36.0," in version
        paths = [m + ".lean" for m in mods]
        for src in [*paths, "Emit.lean"]:
            dest = path / src
            dest.parent.mkdir(exist_ok=True, parents=True)
            data = (ROOT / src).read_bytes()
            if src == "CnLaw/Impact/Rule.lean" and not after:
                assert data.count(b"def current := after") == 1
                data = data.replace(b"def current := after", b"def current := before")
            dest.write_bytes(data)
        for mod in mods:
            t = run("lean", "-o", mod + ".olean", mod + ".lean")
            assert not t, t
        parsed = ir.rt.decode(
            run(
                "lean", "--deps-json", "--stdin", data=("\n".join(paths) + "\n").encode()
            ).encode()
        )
        heads = ir.headers(paths, parsed)
        g = ir.build(
            {n: "CnLaw.Impact." + n for n in roots}, heads, lambda q: (path / q).read_text("utf8")
        )
        envsig = {"lean": version, "fixture": "age-only", "graph": origin}
        gr = {"graph": g, "environment": envsig, "keys": ir.checkers(envsig, g)}
        ext = "".join(str(int(ref(r, after))) for r in rs)
        (path / "external.txt").write_text(ext, encoding="utf8")
        rows = run("lean", "--run", "Emit.lean")
        assert len(rows.splitlines()) == len(rs)
        vals = {}
        for i, (r, line) in enumerate(zip(rs, rows.splitlines(), strict=True), 1):
            cells = line.split("\t")
            assert cells[:6] == [
                str(i),
                str(r["years"]),
                r["conduct"],
                r["harm"],
                str(int(r["egregious"])),
                str(int(r["approved"])),
            ], (i, r, line)
            assert len(cells) == 15 and set(cells[6:]) <= {"0", "1"}
            a, v1, v2, e1, e2, s1, s2, m1, m2 = [x == "1" for x in cells[6:]]
            expected = ref(r, after)
            assert a == expected and v1 == e1 == a and v2 == e2 == (a and r["years"] < 16)
            assert s1 == ref(r, False) and s2 == (s1 and r["years"] < 16)
            assert not (m1 or m2)
            vals[r["id"]] = [a, v1, v2, e1, e2, s1, s2, m1, m2]
        return gr, vals, rows


def main():
    rs = grid()
    graphs = []
    values = []
    for updated, tag in [(False, "old"), (True, "new")]:
        gr, vs, raw = stage(rs, updated, "scripts/lean_replay_graph.py")
        put(ROOT / (tag + ".tsv"), raw)
        graphs.append(gr)
        values.append(vs)
    report = ir.explain(*graphs)
    assert set(report["invalidated"]) == {"C19Direct", "C38Direct"}
    assert set(report["unchanged_roots"]) == {"C19External", "C38External"}
    assert set(report["changed_modules"]) == {"CnLaw.Impact.Rule"}
    assert set(x for x in roots if graphs[0]["keys"][x] != graphs[1]["keys"][x]) == set(
        report["invalidated"]
    )
    put(ROOT / "dependencies.json", fmt(dict(old=graphs[0], new=graphs[1], delta=report)))
    before, after = values

    def changed(j):
        return sorted(k for k in before if before[k][j] != after[k][j])

    keys = changed(0)
    assert all(changed(i) == keys for i in [1, 2, 3, 4])
    assert all(not changed(i) for i in [5, 6, 7, 8])
    assert all(before[k][0] and not after[k][0] for k in keys)
    assert [k for k in after if after[k][1] != after[k][5]] == keys
    assert [k for k in after if after[k][2] != after[k][6]] == keys
    s = "id\told\tnew\n" + "".join(
        f"{k}\t{int(before[k][0])}\t{int(after[k][0])}\n" for k in before
    )
    put(ROOT / "matched.tsv", s)
    different = [r["id"] for r in rs if ref(r, False, False) != ref(r, True)]
    result = dict(
        n=len(rs),
        values=2 * len(rs),
        changes=keys,
        oldTrue=sum(v[0] for v in before.values()),
        newTrue=sum(v[0] for v in after.values()),
        mask=len(changed(7)),
        stale=len(changed(5)),
        D19=changed(1),
        D38=changed(2),
        external19=changed(3),
        external38=changed(4),
        witnesses=[r for r in rs if r["id"] in keys],
        counterfactual_altered_class=different,
        disagreed=0,
        invalidated=report["invalidated"],
    )
    put(ROOT / "age-summary.json", fmt(result))
    print("age PASS", len(rs), len(keys), keys, "relabel", len(different))


if __name__ == "__main__":
    main()
