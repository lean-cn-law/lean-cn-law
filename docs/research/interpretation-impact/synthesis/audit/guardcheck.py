"""Verify the additional scope guard in the certified S environment, reusing exact imports."""

import csv
import hashlib
import json
import os
import re
import runpy
import subprocess
import tempfile
from pathlib import Path

P = Path(__file__).resolve().parent
os.chdir(P)


def read(p):
    return json.loads(Path(p).read_bytes())


def sha(f):
    return hashlib.sha256(Path(f).read_bytes()).hexdigest()


original = Path("result/proofs/runs.json")
data = read(original)
tool = P / "work/walk"
assert sha(tool) == read("result/scan.json")["tool"]
assert subprocess.check_output(["lean", "--version"], text=True).strip() == data["lean"]
d = Path(tempfile.mkdtemp(prefix="guard-", dir="work")).resolve()
env = dict(os.environ, LEAN_PATH=str(d), LEAN_NUM_THREADS="1")
out = Path("result/guardProofs")
out.mkdir(exist_ok=True, parents=True)
base = {m: v["object"] for m, v in data["loaded"]["s"].items()}
for v in data["runs"]:
    if v["label"] == "s":
        assert v["origin"] == sha(v["input"])
        base[v["module"]] = v["object"]
for m, h in base.items():
    f = Path(m.replace(".", "/") + ".olean")
    p = next(x / f for x in Path("work").glob("test-*/s") if (x / f).exists() and sha(x / f) == h)
    (d / f).parent.mkdir(exist_ok=True, parents=True)
    os.link(p, d / f)
calls = []


def run(args):
    s = subprocess.run(
        args,
        cwd=d,
        env=env,
        stdin=subprocess.DEVNULL,
        stderr=subprocess.STDOUT,
        stdout=subprocess.PIPE,
        timeout=140,
    )
    log = s.stdout.decode()
    assert s.returncode == 0 and ": warning:" not in log and ": error:" not in log, log[:860]
    calls.append(
        dict(
            args=[x.replace(str(P) + "/", "") for x in args],
            rc=s.returncode,
            output=hashlib.sha256(s.stdout).hexdigest(),
        )
    )
    return log


files = ["kernel/Guard637.lean", "result/guards/Contrasts637.lean"]
for f in files:
    name = Path(f).name
    src = Path(f).read_bytes()
    assert not re.search(
        rb"\b(unsafe|partial|sorry|admit|native_decide|maxRecDepth|axiom)\b", src
    )
    (d / name).write_bytes(src)
    assert not run(["lean", "-j1", "-o", Path(f).stem + ".olean", name]).strip()
names = {
    v: i
    for i, line in enumerate(Path(files[0]).read_text().splitlines(), 1)
    for v in re.findall(r"^theorem\s+([^\s(:]+)", line)
}
full = {}
edges = []
for line in run([str(tool), "Guard637"]).splitlines():
    m, n, k, att, roots, arena, t, v, links = json.loads(line)
    if k == "thm" and n.split(".")[-1] in names:
        full[n] = names[n.split(".")[-1]]
    edges.extend(
        ("s", m, n, how, owner, y)
        for how, ls in [("type", t), ("value", v), ("structural", links)]
        for y, owner in ls
    )
assert len(full) == len(names) > 0
assert any(e[-1] == "Joint637.Need.optimal_iff" and e[3] == "value" for e in edges)
(d / "Check.lean").write_text(
    "import Guard637\n" + "".join("#print axioms " + n + "\n" for n in sorted(full))
)
log = run(["lean", "-j1", "Check.lean"])
(out / "s-Guard637.log").write_text(log)
deps = {
    n: sorted(filter(None, re.split(r",\s*", a)))
    for n, a in re.findall(
        r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", log
    )
}
assert set(deps) == set(full) and all(
    set(t) <= {"propext", "Quot.sound", "Classical.choice"} for t in deps.values()
)
for key, vals in [
    (
        "names",
        [("s", "Guard637", n, files[0], i, ",".join(deps[n]) or "-") for n, i in full.items()],
    ),
    ("edges", edges),
]:
    header = Path("result/proofs/" + key + ".tsv").read_text().splitlines()[0].split("\t")
    with (out / (key + ".tsv")).open("w", newline="") as f:
        t = csv.writer(f, delimiter="\t", lineterminator="\n")
        t.writerow(header)
        t.writerows(sorted(vals))
h = read("result/guards/summary.json")["guards"]
assert h == Path(files[1]).read_text().count("#guard ")
report = dict(
    checked=sha(original),
    sources={f: sha(f) for f in files + ["retire.py", "guardcheck.py"]},
    imports=base,
    calls=calls,
    axioms=deps,
    guards=h,
)
(out / "runs.json").write_text(json.dumps(report, indent=1, sort_keys=True) + "\n")
print("names", len(full), "guards", h, "imports", len(base))

# Keep historical counts fixed. Check A05→A06 in this exact S context.
runpy.run_path(str(P / "withdrawal.py"))["verify_lean"](d, run, tool)
