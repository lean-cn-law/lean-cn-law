"""Replay in a fresh directory with Lean 4.36 and Python 3.11+. No network."""
import csv
import hashlib
import importlib.util
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
OLD = ROOT.parent / "targets" / "lean"
PINNED = ("Discover", "Cover")
NEW = ("Kernel", "Boundary", "Least", "Limits", "Check", "Link", "Residual", "Bench")
PRED = ("prediction", "without1", "without2", "without3")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def manifest():
    recorded = {}
    for line in (ROOT / "SHA256SUMS").read_text("utf8").splitlines():
        digest, path = line.split("  ", 1)
        assert path not in recorded
        recorded[path] = digest
    files = {f.relative_to(ROOT).as_posix(): f for f in ROOT.rglob("*")
             if f.is_file() and "__pycache__" not in f.parts and f != ROOT / "SHA256SUMS"}
    for stem in PINNED:
        files["../targets/lean/" + stem + ".lean"] = OLD / (stem + ".lean")
    assert set(files) == set(recorded)
    for name, file in files.items():
        assert sha(file.read_bytes()) == recorded[name], name


def rows(name):
    with (ROOT / name).open(encoding="utf8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def lean(tmp, *args):
    env = dict(os.environ, LEAN_PATH=str(tmp))
    run = subprocess.run(["lean", *args], cwd=tmp, env=env, stdin=subprocess.DEVNULL,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = run.stdout.decode()
    if run.returncode or "warning:" in log or "error:" in log:
        raise RuntimeError((args, run.returncode, log[:3000]))
    return log


def compile_and_audit(tmp, expected):
    version = lean(tmp, "--version").strip()
    assert re.search(r"\b4\.36\.0\b", version), version
    decls = []
    for stem in PINNED + NEW:
        parent = OLD if stem in PINNED else ROOT / "lean"
        name = stem + ".lean"
        shutil.copyfile(parent / name, tmp / name)
        source = (tmp / name).read_text("utf8")
        assert not re.search(r"\b(sorry|admit|native_decide|axiom|maxRecDepth|unsafe)\b", source)
        for i, line in enumerate(source.splitlines(), 1):
            match = re.match(r"^theorem\s+(\w+)", line)
            if match:
                ns = stem if stem in PINNED else "OpenExt"
                decls.append((ns + "." + match[1], name, i))
        lean(tmp, "-o", stem + ".olean", name)
    assert len({name for name, _, _ in decls}) == len(decls)
    src = "import Residual\nimport Limits\n" + "".join(
        "#print axioms " + n + "\n" for n, _, _ in decls)
    (tmp / "Inspect.lean").write_text(src, encoding="utf8")
    lines = lean(tmp, "Inspect.lean").splitlines()
    fresh = clean = 0
    for (name, file, i), line, record in zip(decls, lines, rows("proofs.tsv"), strict=True):
        assert line.startswith("'" + name + "' "), line
        status = line.split("' ", 1)[1]
        deps = []
        if status != "does not depend on any axioms":
            assert status.startswith("depends on axioms: [") and status.endswith("]")
            deps = status.split("[")[1][:-1].split(", ")
            assert set(deps) <= ALLOWED
        new = name.startswith("OpenExt.")
        fresh += new
        clean += new and not deps
        assert record == dict(name=name, file=file, line=str(i),
                              category="new" if new else "pinned",
                              axioms=",".join(deps) or "-"), name
    assert dict(new=fresh, new_without_axioms=clean, pinned=len(decls)-fresh) == expected
    print(version, expected, flush=True)
    return lean(tmp, "--run", "Bench.lean")


def scores(records, column):
    # TP, TN, FP, FN, unknown on positive / negative examples.
    totals = [0] * 6
    for row in records:
        pred = row[column] if column in PRED else column
        truth = row["label"]
        assert truth in ("yes", "no")
        index = {"yes": (0, 2), "no": (3, 1), "unknown": (4, 5)}[pred][truth == "no"]
        totals[index] += 1
    return totals


def cases(tmp, partial, batch, expected, records):
    payload = [{k: row[k] for k in ("id", "domain", "bits")} for row in records]
    path = tmp / "input.json"
    raw = (json.dumps(payload, indent=2) + "\n").encode()
    assert sha(raw) == expected["input_sha256"]
    path.write_bytes(raw)
    output = subprocess.check_output([sys.executable, "-I", "-B", ROOT / "predict.py", path],
                                     cwd=tmp, stdin=subprocess.DEVNULL)
    assert sha(output) == expected["prediction_sha256"]
    predictions = {p["id"]: [p["pred"], *p["drop"]] for p in json.loads(output)}
    for row in records:
        assert predictions[row["id"]] == partial[row["bits"]] == [row[k] for k in PRED]
        assert row["strict"] == ("?" if row["case"] == "C1" else row["label"])
    for scope, want in expected["counts"].items():
        selected = [r for r in records if scope in ("all", r["domain"]) or
                    (scope == "strict_without_C1" and r["strict"] != "?")]
        actual = {k: scores(selected, k) for k in PRED + ("yes", "no")}
        assert list(actual.values()) == [want[k] for k in
            ("full", "drop1", "drop2", "drop3", "alwaysYes", "alwaysNo")]
    pairs = []
    for x, y in itertools.combinations(records, 2):
        if x["domain"] == y["domain"] and x["label"] != y["label"]:
            if all(a == b or "?" in (a, b) for a, b in zip(x["bits"], y["bits"])):
                pairs.append([x["case"], y["case"], x["bits"] == y["bits"]])
    assert pairs == expected["same_completion"]
    print(batch, "TP TN FP FN unknown+ unknown-", scores(records, "prediction"))


def main():
    if not __debug__:
        raise SystemExit("Assertions required")
    manifest()
    spec = importlib.util.spec_from_file_location("checks", ROOT / "checks.py")
    checks = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checks)
    expected = json.loads((ROOT / "expected.json").read_bytes())
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        lines = compile_and_audit(tmp, expected["proofs"])
        assert sha(lines.encode()) == expected["grid_sha256"]
        partial, grid = checks.cube(lines)
        assert len(partial) == expected["partial"] and grid == expected["grid"]
        assert checks.repairs() == expected["post_reveal"]
        records = rows("cases.tsv")
        assert {r["batch"] for r in records} == {"first", "followup"}
        for k in ("id", "case", "url"):
            assert len({r[k] for r in records}) == len(records)
        for batch in ("first", "followup"):
            cases(tmp, partial, batch, expected[batch], [r for r in records if r["batch"] == batch])
        print("PASS", sum(g["pass_count"] + g["fail_count"] for g in grid), "grid checks")


if __name__ == "__main__":
    main()
