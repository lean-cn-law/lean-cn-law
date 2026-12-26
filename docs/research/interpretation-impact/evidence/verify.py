"""Replay research modules in a clean directory, with no network or project build."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from functools import lru_cache
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[3]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")


def check(ok, context):
    if not ok:
        raise ValueError(context)


@lru_cache(maxsize=None)
def read(key):
    if key.startswith("import "):
        return key + "\n"
    if key.startswith("early/"):
        path = ROOT.parent / "rounds/lean" / key[6:]
    elif key.startswith("repo/"):
        path = REPO / key[5:]
    else:
        path = ROOT / "lean" / key
    check(path.resolve().is_relative_to(REPO) and path.suffix == ".lean", key)
    return path.read_text(encoding="utf-8")


def inputs():
    expected = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        check(name not in expected, ("repeated file", name))
        expected[name] = digest
    hashes = {f.relative_to(ROOT).as_posix(): hashlib.sha256(f.read_bytes()).hexdigest()
              for f in ROOT.rglob("*") if f.suffix in {".json", ".lean", ".tsv", ".py"}}
    check(expected == hashes, "verify SHA256SUMS for files in evidence/")
    modules = json.loads((ROOT / "modules.json").read_bytes())
    indexed = {k for parts in modules.values() for k in parts if k[0].isdigit()}
    actual = {f.relative_to(ROOT / "lean").as_posix() for f in (ROOT / "lean").rglob("*.lean")}
    check(indexed == actual, sorted(indexed ^ actual))
    targets = {k: [] for k in modules}
    graph, refs, ids, positions = set(), [], set(), set()
    with (ROOT / "declarations.tsv").open(encoding="utf-8") as fh:
        for row in csv.DictReader(fh, delimiter="\t"):
            key, m, name = row["file"], row["module"], row["declaration"]
            uid = row["id"]
            for label in (uid, row["alias"]):
                if label != "-":
                    check(label not in ids, label)
                    ids.add(label)
            if row["graph"] == "yes":
                graph.add(uid)
            if row["dependencies"] != "-":
                for dest in row["dependencies"].split(","):
                    refs.append((uid, dest.removeprefix("~")))
            line = int(row["line"])
            location = (key, line, name)
            check(location not in positions, location)
            positions.add(location)
            check(line > 0 and name.split(".")[-1] in read(key).splitlines()[line - 1], row)
            if m == "-":
                check(key.startswith("early/"), row)
                continue
            check(modules[m][-1] == key and name not in targets[m], (m, name))
            targets[m].append(name)
    check((len(ids), len(positions), len(graph), len(refs)) == (4361, 4321, 2383, 2932),
          "historical graph counts")
    check(all(u in graph and v in graph for u, v in refs), "dangling edge")
    check(sum(map(len, targets.values())) == 2368, "incomplete declaration list")
    # Separate versions of the same exercise must never share a compilation unit.
    for m in targets:
        if m.startswith(("Challenge", "Reversed", "Solution", "Drift")) and not targets[m]:
            if m.endswith(("42", "45")):
                targets[m] = ["Check" + m[-2:] + ".direction"]
            elif m.endswith("60"):
                targets[m] = ["r60_all_tests"] if "General" in m else ["r60_hidden_pair", "r60_pivot"]
    check(sum(map(len, targets.values())) == 2382, "control coverage")
    return modules, targets


def audit(log, targets):
    seen = set()
    for name, deps in REPORT.findall(log):
        names = {x.strip() for x in deps.split(",") if x.strip()}
        check(names <= ALLOWED, (name, names))
        seen.add(name)
    check(not (set(targets) - seen), ("missing audit output", sorted(set(targets) - seen)))


def build(lean, m, code, targets, tmp):
    path = tmp / (m.replace(".", "/") + ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    # Append only in the temporary copy so the line index stays stable.
    path.write_text(code + "\n" + "".join(f"#print axioms {n}\n" for n in targets),
                    encoding="utf-8")
    cmd = [lean, "-j1", "-o", str(path.with_suffix(".olean")), str(path)]
    proc = subprocess.run(cmd, cwd=tmp, text=True, encoding="utf-8", stderr=subprocess.STDOUT,
                          stdout=subprocess.PIPE, env={**os.environ, "LEAN_PATH": str(tmp)})
    check(not proc.returncode, (m, proc.stdout[-2000:]))
    audit(proc.stdout, targets)
    if m == "Probe63":
        from experiment import compare
        data = next(x for x in proc.stdout.splitlines() if x.startswith("{"))
        compare(json.loads(data)["data"])
    if m == "ProofGrid63":
        grid = json.loads(next(x for x in proc.stdout.splitlines() if x.startswith("[{")))
        observed = [(k["rows"], k["checks"], k["passes"]) for k in grid]
        check(observed == [(n, flags, passes) for n in (12288, 6912)
                           for flags, passes in [([0, 1, 1, 0, 1, 1], 3),
                                                  ([0, 0, 0, 0, 1, 1], 14)]], observed)
        print("ProofGrid63", [(k["checks"], k["passes"]) for k in grid])


def main(jobs):
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=REPO, text=True).strip()
    lean = (Path(prefix) / "bin" / "lean").resolve(strict=True)
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    check("version 4.36.0," in version, version)
    print(version)
    modules, targets = inputs()
    code = {m: "\n".join(read(k) for k in parts) for m, parts in modules.items()}
    deps = {m: set(re.findall(r"^(?:public )?import +([\w.]+)", s, re.M)) - {"Std", "Lean", "Init"}
            for m, s in code.items()}
    check(not (set().union(*deps.values()) - set(modules)), "unknown import")
    order = TopologicalSorter(deps)
    order.prepare()
    done, failed, pending = set(), set(), {}
    with tempfile.TemporaryDirectory() as work, ThreadPoolExecutor(jobs) as pool:
        while order.is_active():
            for m in order.get_ready():
                pending[pool.submit(build, lean, m, code[m], targets[m], Path(work))] = m
            for job in wait(pending, return_when=FIRST_COMPLETED)[0]:
                m = pending.pop(job)
                try:
                    job.result()
                except Exception as exc:
                    failed.add(m)
                    print("FAIL", m, exc, flush=True)
                else:
                    order.done(m)
                    done.add(m)
            if not pending and failed:
                break
    check(done == set(modules), ("failed", sorted(failed), "not built", sorted(set(modules)-done-failed)))
    print("verified", len(done), "units and", sum(map(len, targets.values())), "audit targets including controls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    main(parser.parse_args().jobs)
