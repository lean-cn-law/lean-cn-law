"""Rebuild the pinned impact study in a clean directory, without a network or a workbench."""

import argparse
import csv
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[3]
JOBS = ("experiment", "graphs", "costs", "casecheck", "screencheck", "decisioncheck", "audit")
RUNNERS = {"DetectorRun": "detector", "ScreenRun": "screen", "DecisionRun": "decisions"}
TABLES = ("proofs.tsv", "dependencies.tsv", "roots.json")
REPORTS = (
    "age-summary.json",
    "matched.tsv",
    "old.tsv",
    "new.tsv",
    "dependencies.json",
    "costs.json",
    "graphs.json",
    "case-check.json",
    "case-check.log",
    "RunCodes.lean",
    "detector.tsv",
    "decisions.tsv",
    "decision-check.json",
    "screen.tsv",
    "audit.json",
    "axioms.log",
    "body.log",
    *TABLES,
)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path):
    return json.loads(path.read_bytes())


def prepare(work):
    def copy(src, dest, required=None):
        target = work / dest
        assert src.resolve().is_relative_to(REPO) and not src.is_symlink(), src
        assert target.resolve().is_relative_to(work) and not target.exists(), dest
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, target)
        if required is not None and digest(target) != required:
            raise ValueError(f"source digest mismatch: {dest}")

    with (ROOT / "modules.tsv").open(encoding="utf8", newline="") as stream:
        modules = []
        for row in csv.DictReader(stream, delimiter="\t"):
            mod = row["module"]
            copy(REPO / row["path"], mod.replace(".", "/") + ".lean", row["sha256"])
            modules.append(mod)
    assert len(modules) == 24
    (work / "modules.json").write_text(json.dumps(modules), encoding="utf8")
    for mod in ("Inspect", *RUNNERS):
        copy(ROOT / "lean" / (mod + ".lean"), mod + ".lean")
    for path, required in read_json(ROOT / "inputs/imports.json").items():
        assert path.startswith("scripts/") and path.endswith(".py")
        copy(REPO / path, path, required)
    for job in ("reference", *JOBS):
        copy(ROOT / (job + ".py"), job + ".py")
    for name in (
        "cases.json",
        "sources.json",
        "receiver.tsv",
        "receipt.json",
        "generate.py",
        "challenge-lock.json",
        "challenge-selection.json",
        "challenge.md",
    ):
        copy(ROOT / "inputs" / name, "inputs/" + name)
    return modules


def replay(work, report):
    modules = prepare(work)
    env = dict(
        os.environ,
        LEAN_PATH=str(work),
        LEAN_NUM_THREADS="3",
        TMPDIR=str(work),
        PYTHONDONTWRITEBYTECODE="1",
    )

    def run(*cmd):
        p = subprocess.run(cmd, cwd=work, env=env, capture_output=True, timeout=180)
        if p.returncode or p.stderr or b"warning:" in p.stdout or b"error:" in p.stdout:
            raise RuntimeError((cmd, p.returncode, p.stdout[-1500:], p.stderr[-1500:]))
        return p.stdout

    def py(script):
        return run(sys.executable, "-I", "-B", script).decode().strip()

    version = run("lean", "--version").decode().strip()
    if "version 4.36.0," not in version:
        raise RuntimeError(f"expected Lean 4.36.0, found {version}")
    assert py("inputs/generate.py") == "1296"
    for mod in modules:
        path = mod.replace(".", "/")
        run("lean", "-o", path + ".olean", path + ".lean")
    for mod, tag in RUNNERS.items():
        (work / (tag + ".tsv")).write_bytes(run("lean", mod + ".lean"))
    for job in JOBS:
        msg = py(job + ".py")
        if not report:
            print(msg, flush=True)
    for tab in TABLES:
        assert (work / tab).read_bytes() == (ROOT / tab).read_bytes(), tab
    expected = read_json(ROOT / "expected.json")
    assert set(expected) == set(REPORTS) - set(TABLES) - {"body.log", "dependencies.json"}
    for name, required in expected.items():
        assert name in REPORTS and digest(work / name) == required, name
    if report:
        sys.stdout.buffer.write((work / report).read_bytes())
    else:
        print(
            "PASS", version, len(modules), "modules; matches the theorem and dependency tables."
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O: assertions are part of the checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--show", choices=REPORTS, help="print one report to stdout after verification"
    )
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="interpretation-impact-") as tmp:
        replay(Path(tmp).resolve(), args.show)
