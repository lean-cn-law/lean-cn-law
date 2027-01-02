"""Recheck the joint kernel. Run after build_units.py, scan.py, join.py, replay.py.
Each verification context has a separate search path. Do not mix the two Separate47s."""

import csv
import hashlib
import json
import os
import re
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

P = Path(__file__).resolve().parent
os.chdir(P)


def read(f):
    return json.loads(Path(f).read_bytes())


def sha(f):
    return hashlib.sha256(Path(f).read_bytes()).hexdigest()


units = read("result/units.json")
plan = read("result/plan.json")
out = P / "result/proofs"
out.mkdir(parents=True, exist_ok=True)
tool = P / "work/walk"
assert sha(tool) == read("result/scan.json")["tool"]
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert version == units["toolchain"] and "4.36.0" in version
L = Path("kernel")
rows = list(csv.DictReader(open("result/audit/instances.tsv", encoding="utf-8"), delimiter="\t"))
sample = sorted(
    {
        x["occurrence"].split("|")[0][2:]
        for x in rows
        if x["registration"] in {"R16-29f401bfb4", "R39-9fdb56b0d9"}
    }
)
assert len(sample) == 9 and "Batch39Applications" in sample
w = Path(tempfile.mkdtemp(prefix="test-", dir="work")).resolve()
envs = {}
loaded = {}


def whitelist(label, roots):
    d = w / label
    d.mkdir()
    hist = {}

    def visit(key):
        v = plan[key]
        m = key[2:]
        if m in hist:
            assert hist[m]["source"] == key
            return
        h = units["results"][key]["object"]
        obj = P / "work" / key[0] / Path(m.replace(".", "/") + ".olean")
        assert sha(obj) == h and sha(obj.with_suffix(".lean")) == v["hash"], key
        rel = obj.relative_to(P / "work" / key[0])
        (d / rel).parent.mkdir(parents=True, exist_ok=True)
        os.link(obj, d / rel)
        hist[m] = dict(source=key, object=h)
        for dep in v["imports"]:
            visit(key[:2] + dep)

    for key in roots:
        visit(key)
    envs[label] = d
    loaded[label] = hist


whitelist("r", ["R/Separate47"] + ["R/" + q for q in sample])
whitelist("s", ["S/Connective7", "R/Cuts63"])
assert loaded["s"]["Separate47"]["source"] == "S/Separate47"
assert loaded["r"]["Separate47"]["source"] == "R/Separate47"
axiomPat = re.compile(
    r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
)
ok = {"propext", "Quot.sound", "Classical.choice"}


def run(m, label="s", dynamic=None, template=None):
    path = envs[label]
    env = dict(os.environ, LEAN_PATH=str(path), LEAN_NUM_THREADS="1")
    src = L / (m + ".lean") if not template else Path(template)
    original = dynamic if dynamic != None else src.read_text(encoding="utf-8")
    assert not re.search(
        r"\b(sorry|axiom|admit|native_decide|maxRecDepth|unsafe|partial)\b", original
    ), m
    nsrc = path / (m + ".lean")
    nsrc.write_bytes(original.encode())
    info = dict(
        label=label,
        module=m,
        input=str(src),
        origin=sha(src),
        text=sha(nsrc),
        imports=re.findall("^import (.*)$", original, re.M),
    )
    calls = []

    def go(args):
        t0 = time.time()
        a = subprocess.run(
            args,
            cwd=path,
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=140,
        )
        txt = (a.stdout + a.stderr).decode()
        assert a.returncode == 0 and ": warning:" not in txt and ": error:" not in txt, (
            m,
            txt[:1050],
        )
        calls.append(
            dict(
                args=[x.replace(str(P) + "/", "") for x in args],
                rc=a.returncode,
                sec=round(time.time() - t0, 3),
                digest=hashlib.sha256(txt.encode()).hexdigest(),
            )
        )
        return txt

    comp = go(["lean", "-j1", "-o", m + ".olean", m + ".lean"])
    assert not comp.strip(), comp[:180]
    info["object"] = sha(path / (m + ".olean"))
    source = {}
    for i, line in enumerate(original.splitlines(), 1):
        if q := re.match(r"^theorem\s+([^\s:{(]+)", line):
            source[q[1]] = i
    assert len(source) == original.count("\ntheorem ")
    cs = [json.loads(line) for line in go([str(tool), m]).splitlines()]
    names = {
        c[1]: source[c[1].split(".")[-1]]
        for c in cs
        if c[2] == "thm" and c[1].split(".")[-1] in source
    }
    assert len(names) == len(source), (m, source, names)
    edges = []
    decls = []
    for mod, n, k, attr, _, _, ts, vs, os_ in cs:
        assert mod == m
        decls.append((label, m, k, n))
        for how, items in [("value", vs), ("type", ts), ("structural", os_)]:
            for name, owner in items:
                edges.append((label, m, n, how, owner, name))
    deps = {}
    if names:
        af = path / ("Inspect" + m + ".lean")
        af.write_text(
            "import " + m + "\n" + "".join("#print axioms " + n + "\n" for n in names),
            encoding="utf-8",
        )
        prints = go(["lean", "-j1", af.name])
        for n, a in axiomPat.findall(prints):
            assert n not in deps and n in names, n
            deps[n] = sorted(filter(None, re.split(r",\s*", a)))
            assert set(deps[n]) <= ok
        assert set(deps) == set(names), (m, len(deps), len(names))
        (out / (label + "-" + m + ".log")).write_bytes(prints.encode())
    info.update(lines=names, axioms=deps, runs=calls)
    return info, decls, edges


final = []
with ThreadPoolExecutor(min(3, int(os.environ["AUDIT_JOBS"]))) as pool:

    def layer(*args):
        final.extend(pool.map(lambda x: run(*x), args))

    layer(("Obligation637", "r"), ("Obligation637", "s"), ("Route637", "r"))
    layer(("Recall637", "r"), ("Recall637", "s"))
    layer(("Bindings637",))
    layer(("Combined637",), ("Events637",), ("Scope637",))
    layer(("Front637",), ("Cases637", "s", None, "result/menus/Cases637.lean"))
    layer(("Carry637",))
    layer(("Negative637",))
    body = (L / "Adapter.in").read_text(encoding="utf-8")
    layer(
        *[
            (
                "F" + m,
                "r",
                body.replace("MODULE", m).replace("ADAPTER", "F" + m),
                "kernel/Adapter.in",
            )
            for m in sample
        ]
    )


def table(f, columns, data):
    with (out / f).open("w", encoding="utf-8", newline="") as t:
        wr = csv.writer(t, delimiter="\t", lineterminator="\n")
        wr.writerow(columns.split())
        wr.writerows(sorted(data))


infos = [z[0] for z in final]
edges = [e for z in final for e in z[2]]
names = [
    (v["label"], v["module"], n, v["input"], v["lines"][n], ",".join(a) or "-")
    for v in infos
    for n, a in v["axioms"].items()
]
vnames = {e[5] for e in edges if e[3] == "value"}
required = {
    "S7.System.finiteLeast",
    "S7.System.basisLeast",
    "S7.System.indispensable",
    "S6.File.transport",
    "S7.Register.bounds",
    "S4Menu.wholeSets",
    "Separate47.separation",
    "Cuts63.criterion",
    "S7.Finite.dynamic",
    "S7.Finite.computes",
    "S7.Finite.finiteRows",
}
assert required <= vnames, required - vnames
core = {n for label, m, n, *_ in names if label == "s" and m != "Negative637"}
counts = dict(
    modules=len(infos),
    inputs=len({v["input"] for v in infos}),
    public=len(names),
    named=len({n for _, _, n, *_ in names}),
    core=len(core),
    controls=sum(m == "Negative637" for _, m, *_ in names),
    routeAdapters=len(sample),
    calls=len(edges),
    guards=read("result/menus/counts.json")["guards"],
    noAxioms=sum(t[-1] == "-" for t in names),
    oldModules={k: len(v) for k, v in loaded.items()},
)
table("names.tsv", "context module name source line axioms", names)
table("locals.tsv", "context module kind name", [q for z in final for q in z[1]])
table("edges.tsv", "context module caller kind imported callee", edges)
(out / "runs.json").write_bytes(
    (
        json.dumps(
            dict(
                lean=version,
                scripts={f: sha(f) for f in ["proofs.py", "Walk.lean", "replay.py", "retire.py"]},
                loaded=loaded,
                required=sorted(required),
                summary=counts,
                runs=infos,
            ),
            ensure_ascii=False,
            sort_keys=True,
            indent=1,
        )
        + "\n"
    ).encode()
)
print(counts, flush=True)
