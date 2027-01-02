"""Assemble the actual public R compilation units and the separate S evidence universe."""

import collections
import csv
import graphlib
import hashlib
import json
import os
import re
import subprocess
import time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

P = Path(__file__).resolve().parent
os.chdir(P)


def read(q):
    return Path(q).read_text(encoding="utf-8")


def js(q):
    return json.loads(read(q))


def digest(b):
    return hashlib.sha256(b).hexdigest()


def sha(q):
    return digest(Path(q).read_bytes())


def put(q, data):
    q = Path(q)
    q.parent.mkdir(parents=True, exist_ok=True)
    q.write_text(
        json.dumps(data, ensure_ascii=False, sort_keys=True, indent=1) + "\n", encoding="utf-8"
    )


def table(q):
    return list(csv.DictReader(read(q).splitlines(), delimiter="\t"))


def leanpath(m):
    return Path(m.replace(".", "/") + ".lean")


def leanenv(d):
    return dict(os.environ, LEAN_PATH=str(d.resolve()), LEAN_NUM_THREADS="1")


A = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
ok = {"propext", "Quot.sound", "Classical.choice"}


def assemble():
    r = Path("refR")
    s = Path("refS")
    src = {}
    meta = {}

    def register(k, m, pieces, sep, **kw):
        x = ""
        loc = []
        for key, body in pieces:
            if x:
                x += sep
            first = 1 + x.count("\n")
            x += body
            loc.append([key, first, first + len(body.splitlines()) - 1])
        if k == "R" and not kw.get("early"):
            x += "\n" + "".join("#print axioms " + n + "\n" for n in kw["targets"])
        path = Path("work") / k / leanpath(m)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(x, encoding="utf-8")
        deps = sorted(
            set(re.findall(r"^(?:public )?import +([\w.]+)", x, re.M)) - {"Std", "Lean", "Init"}
        )
        deps = [dep for dep in deps if not dep.startswith(("Std.", "Lean.", "Init."))]
        assert k + "/" + m not in meta, (k, m)
        src[k + "/" + m] = x
        meta[k + "/" + m] = dict(
            universe=k, module=m, segments=loc, hash=sha(path), imports=deps, **kw
        )

    def piece(u):
        if u.startswith("import "):
            return u, u + "\n"
        f = (
            r / "rounds/lean" / u[6:]
            if u.startswith("early/")
            else r / u[5:]
            if u.startswith("repo/")
            else r / "evidence/lean" / u
        )
        return u, read(f)

    for no, groups in js(r / "rounds/plan.json").items():
        for i, parts in enumerate(groups, 1):
            label = f"{no}-{i:02}"
            register(
                "R",
                f"Early{no}X{i:02}",
                [
                    piece("import Lean" if part == "importLean" else "early/" + part + ".lean")
                    for part in parts
                ],
                "",
                early=label,
            )
    targets = collections.defaultdict(list)
    for row in table(r / "evidence/declarations.tsv"):
        if row["module"] != "-":
            targets[row["module"]].append(row["declaration"])
    for m, parts in js(r / "evidence/modules.json").items():
        t = targets[m]
        if not t and m.startswith(("Challenge", "Reversed", "Solution", "Drift")):
            if m.endswith(("42", "45")):
                t = ["Check" + m[-2:] + ".direction"]
            if m.endswith("60"):
                t = ["r60_all_tests"] if "General" in m else ["r60_hidden_pair", "r60_pivot"]
        register("R", m, list(map(piece, parts)), "\n", targets=t)
    assert sum(len(v.get("targets", [])) for v in meta.values()) == 2382
    ver = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.36.0," in ver, ver
    for row in table("s-units.tsv"):
        p = s / row["file"]
        assert sha(p) == row["sha256"]
        register("S", row["module"], [(row["file"], read(p))], "")
    for k, v in meta.items():
        for d in v["imports"]:
            assert k[:2] + d in meta, (k, d)
    put("result/plan.json", meta)
    return src, meta, ver


def run():
    started = time.time()
    src, meta, ver = assemble()
    print(ver, len(meta), "compilation units", flush=True)
    frozen = js("refR/rounds/expected.json")
    results = {}
    failed = {}
    cache = Path("work/cache")
    cache.mkdir(parents=True, exist_ok=True)

    def process(k):
        v = meta[k]
        m = v["module"]
        u = v["universe"]
        w = Path("work") / u
        path = leanpath(m)
        obj = path.with_suffix(".olean")
        key = digest(
            json.dumps(
                [ver, m, v["hash"], [results[u + "/" + d]["key"] for d in v["imports"]]]
            ).encode()
        )

        args = ["lean", "-j1", "--json", "-o", str(obj), str(path)]
        stamp = time.time()
        a = subprocess.run(
            args,
            cwd=w,
            env=leanenv(w),
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=240,
        )
        log = cache / (k.replace("/", "-") + ".out")
        log.write_bytes(a.stdout + a.stderr)
        assert a.returncode == 0 and not a.stderr, (k, a.returncode, read(log)[-400:])
        expected = {
            i: t.split()[2]
            for i, t in enumerate(src[k].splitlines(), 1)
            if t.startswith("#print axioms ")
        }
        seen = {}
        other = []
        warnings = []
        for ln in a.stdout.decode().splitlines():
            entry = json.loads(ln)
            pos = entry["pos"]["line"]
            msg = entry["data"]
            if entry["severity"] != "information":
                assert entry["severity"] == "warning" and not v.get("early"), (k, msg)
                warnings.append(msg)
                continue
            if pos not in expected:
                other.append(msg.replace("\r\n", "\n"))
                continue
            match = A.fullmatch(msg)
            assert match, (k, pos, msg)
            name, deps = match.groups()
            goal = expected.pop(pos)
            assert name == goal or name.endswith("." + goal), (name, goal)
            axioms = sorted(set(filter(None, re.split(r",\s*", deps or ""))))
            assert set(axioms) <= ok, (name, axioms)
            seen[name] = axioms
        assert not expected, (k, list(expected.items())[:2])
        assert set(v.get("targets", [])) <= seen.keys(), k
        val = [
            len(seen),
            len(other),
            digest(json.dumps([sorted(seen), other], ensure_ascii=False).encode()),
        ]
        if v.get("early"):
            assert frozen[v["early"]] == val, (k, val, frozen[v["early"]])
        data = dict(
            mode="compiled",
            command=args,
            key=key,
            object=sha(w / obj),
            out=sha(log),
            code=a.returncode,
            axioms=seen,
            aux=val,
            warnings=len(warnings),
            seconds=round(time.time() - stamp, 3),
        )
        return data

    graph = {k: [k[:2] + v for v in spec["imports"]] for k, spec in meta.items()}
    order = graphlib.TopologicalSorter(graph)
    order.prepare()
    pending = {}
    with ThreadPoolExecutor(min(6, int(os.environ["AUDIT_JOBS"]))) as pool:
        while order.is_active():
            for k in sorted(order.get_ready(), reverse=True):
                if any(v in failed for v in graph[k]):
                    failed[k] = "blocked"
                    order.done(k)
                else:
                    pending[pool.submit(process, k)] = k
            if not pending:
                continue
            for job in wait(pending, return_when=FIRST_COMPLETED)[0]:
                k = pending.pop(job)
                try:
                    results[k] = job.result()
                except Exception as e:
                    failed[k] = repr(e)
                    if len(failed) < 10:
                        print(k, failed[k][:500], flush=True)
                order.done(k)
                if len(results) % 100 == 0:
                    print("ready", len(results), flush=True)
    counts = dict(collections.Counter((k[0] + " " + v["mode"]) for k, v in results.items()))
    report = dict(
        toolchain=ver,
        seconds=round(time.time() - started, 2),
        counts=counts,
        fail=failed,
        results=results,
    )
    put("result/units.json", report)
    print(counts, len(failed), "failed", report["seconds"])
    assert not failed
    # Ask for the complete S inventory again, including imported definitions.
    scope = Path("work/S")
    records = table("refS/complete.tsv")
    witness = scope / "CheckCatalog.lean"
    witness.write_text(
        "import Connective7\n" + "".join("#print axioms " + r["name"] + "\n" for r in records),
        encoding="utf-8",
    )
    output = subprocess.check_output(
        ["lean", "-j1", witness.name],
        cwd=scope,
        env=leanenv(scope),
        stdin=subprocess.DEVNULL,
        text=True,
    )
    deps = {
        n: sorted(a.strip() for a in (v or "").split(",") if a.strip())
        for n, v in A.findall(output)
    }
    assert len(deps) == len(records) == 951
    for q in records:
        ns = deps[q["name"]]
        assert set(ns) <= ok and ns == sorted(
            [] if q["axioms"] == "none" else q["axioms"].split(",")
        ), (q["name"], ns)
    put("result/procurement-axioms.json", deps)
    print("S targets", len(deps), "no axioms", sum(not v for v in deps.values()), flush=True)


if __name__ == "__main__":
    run()
