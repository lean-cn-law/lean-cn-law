"""Rebuild the proof inventory and the scoped finite controls without network access."""
from pathlib import Path
import csv
import hashlib
import itertools
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def read(path):
    return path.read_text(encoding="utf-8")


def sources(work):
    rows = list(csv.DictReader(read(ROOT / "modules.tsv").splitlines(), delimiter="\t"))
    names = [r["module"] for r in rows]
    assert len(set(names)) == len(rows) == 67
    paths = set()
    for r in rows:
        name = r["module"]
        assert re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", name)
        p = (ROOT.parent / r["path"]).resolve()
        assert p.is_relative_to(ROOT.parent) and p.suffix == ".lean"
        assert hashlib.sha256(p.read_bytes()).hexdigest() == r["sha256"], name
        assert r["prelude"] == ("Obs" if name == "Minimum" else "-")
        paths.add(p)
        src = ("import Obs\n" if name == "Minimum" else "") + read(p)
        assert not re.search(r"\b(sorry|axiom|admit|native_decide|maxRecDepth)\b", src), name
        (work / f"{name}.lean").write_text(src, encoding="utf-8")
    assert set((ROOT / "lean").glob("*.lean")) == {p for p in paths if ROOT in p.parents}
    return names


def inventory(work, run, modules):
    result = []
    for mod in modules:
        path = work / f"{mod}.lean"
        stack = []
        for n, line in enumerate(read(path).splitlines(), 1):
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            if line.startswith("end "):
                assert stack.pop() == line.split()[1]
            if match := re.match(r"^theorem (\w+)", line):
                result.append((mod, n, ".".join(stack + [match[1]])))
        assert not stack
        run("lean", "-o", mod + ".olean", path.name)
    return result


def audit(work, run, modules, declarations):
    source = "".join(f"import {m}\n" for m in modules)
    source += "".join(f"#print axioms {n}\n" for _, _, n in declarations)
    (work / "Audit.lean").write_text(source, encoding="utf-8")
    raw = run("lean", "Audit.lean")
    actual = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", raw)
    lines = []
    for (m, n, name), (found, deps) in zip(declarations, actual, strict=True):
        assert name == found and set(filter(None, deps.split(", "))) <= ALLOWED, (name, found, deps)
        lines.append(f"{m}\t{n}\t{name}\t{deps or 'none'}\n")
    return "".join(lines)


def grid(output):
    # Independent reading of the two published lists. Unlisted pairs mean no hit here.
    cutoff = {9: 20210101, 20: 20210101, 123: 20260815, 136: 20260815, 139: 20260815, 204: 20260815}
    days = (20201231, 20210101, 20210102, 20260814, 20260815, 20260816)
    expected = {}
    for d, case, effect in itertools.product(days, (*cutoff, 10, 205), range(3)):
        expected[d, case, effect] = effect == 0 and case in cutoff and d >= cutoff[case]
    rows = {}
    for line in output.splitlines():
        d, case, effect, value = line.split("|")
        key = int(d), int(case), int(effect)
        assert value in {"true", "false"} and key not in rows
        rows[key] = value == "true"
    assert rows == expected and sum(rows.values()) == 18
    print("Notice controls:", len(rows), "hits:", sum(rows.values()))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="3")

        def run(*cmd):
            p = subprocess.run(cmd, cwd=work, env=env, stdin=subprocess.DEVNULL,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
            if p.returncode or "warning:" in p.stdout or "error:" in p.stdout:
                raise RuntimeError((cmd, p.stdout))
            return p.stdout

        version = run("lean", "--version").strip()
        print(version, flush=True)
        assert "version 4.36.0," in version
        modules = sources(work)
        for file in ("Grid.lean", "InspectAll.lean", "graphAll.py", "experiment.py"):
            shutil.copyfile(ROOT / file, work / file)
        index = inventory(work, run, modules)
        assert len({n for m, i, n in index}) == len(index) == 447
        # The two original stdin harnesses each define main. Import separately.
        core = [d for d in index if d[0] in modules[:48]]
        assert len(core) == 322
        header = "module\tline\tdeclaration\tdependencies\n"
        audited = header + audit(work, run, modules[:48], core)
        (work / "proofsAll.tsv").write_text(audited, encoding="utf-8")
        audited += audit(work, run, modules[48:], index[len(core):])
        assert audited == read(ROOT / "proofs.tsv")
        print("Audited declarations:", len(index), flush=True)
        (work / "bodyAll.log").write_text(run("lean", "InspectAll.lean"), encoding="utf-8")
        print(run(sys.executable, "-I", "-B", "graphAll.py").strip())
        grid(run("lean", "Grid.lean"))
        run(sys.executable, "-I", "-B", "experiment.py")
        data = json.loads(read(work / "results.json"))
        assert data == json.loads(read(ROOT / "expected.json"))
        print("Joint windows:", data["joint"]["graph_and_history"], "PASS")


if __name__ == "__main__":
    main()
