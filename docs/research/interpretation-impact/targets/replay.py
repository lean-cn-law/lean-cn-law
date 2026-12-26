"""Rebuild the observation tests in a temporary directory, with no network or repository writes."""
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT.parents[3]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
if not __debug__:
    raise SystemExit("Assertions required. Do not run with -O.")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def manifest():
    entries = {}
    for line in (ROOT / "SHA256SUMS").read_text("utf8").splitlines():
        sha, name = line.split("  ", 1)
        if name in entries:
            raise ValueError(f"duplicate entry: {name}")
        entries[name] = sha
    actual = {f.relative_to(ROOT).as_posix(): digest(f)
              for f in ROOT.rglob("*")
              if f.is_file() and "__pycache__" not in f.parts and f != ROOT / "SHA256SUMS"}
    assert actual == entries, "missing, extraneous or modified input"


def prepare(tmp):
    for sub in ("checks", "lean", "data"):
        for path in (ROOT / sub).iterdir():
            assert path.is_file() and not (tmp / path.name).exists()
            shutil.copyfile(path, tmp / path.name)
    expected = json.loads((tmp / "expected.json").read_bytes())
    anchors = expected["anchors"]
    for entry in ("early.json", "facts.json", "challenge.json", "legacy.py", "generate.py"):
        assert digest(tmp / entry) == anchors[entry], entry
    r35 = ROOT.parent / "rounds/lean/35"
    combined = b"import Std\n" + (r35 / "Lex.lean").read_bytes() + b"\n" + (r35 / "Forest.lean").read_bytes()
    (tmp / "Forest.lean").write_bytes(combined)
    shutil.copyfile(ROOT.parent / "evidence/lean/61/Chain61.lean", tmp / "Chain61.lean")
    for tag, name in [("R35", "Forest.lean"), ("R61", "Chain61.lean")]:
        assert digest(tmp / name) == anchors[tag], tag
    # The archived source has no audit commands. Append those only to the temporary copy.
    chain = tmp / "Chain61.lean"
    source = chain.read_text("utf8")
    top, nested = source.split("namespace Hole\n")
    audits = [f"#print axioms {ns}.{name}\n"
              for ns, part in [("Chain61", top), ("Chain61.Hole", nested)]
              for name in re.findall(r"^theorem (\w+)", part, re.M)]
    assert len(audits) == 22
    chain.write_bytes((source + "\n" + "".join(audits)).encode())
    parts = ["import Init"]
    for source in json.loads((tmp / "models.json").read_bytes()):
        path = PROJECT / source["file"]
        assert digest(path) == source["sha256"], f"source drift: {path.name}"
        lines = path.read_text("utf8").splitlines()
        ns = source["namespace"]
        spans = []
        for start, end in source["ranges"]:
            assert 1 <= start <= end <= len(lines)
            spans.append("\n".join(lines[start-1:end]))
        parts.append(f"namespace {ns}\n" + "\n\n".join(spans) + f"\nend {ns}")
    (tmp / "Models.lean").write_bytes(("\n\n".join(parts) + "\n").encode())
    return expected


def run(tmp):
    expected = prepare(tmp)
    env = dict(os.environ, LEAN_PATH=str(tmp), ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0")
    env.setdefault("LEAN_NUM_THREADS", "2")
    names = set()
    counts = {}

    def execute(*args):
        process = subprocess.run(args, cwd=tmp, env=env, stdin=subprocess.DEVNULL,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if process.returncode:
            sys.stderr.buffer.write(process.stdout + process.stderr)
            raise RuntimeError(f"{args[0]} {args[-1]} returned {process.returncode}")
        return process.stdout.replace(b"\r\n", b"\n")

    def python(script, *args):
        return execute(sys.executable, "-I", "-B", "-X", "utf8", script + ".py", *args)

    def build(modules):
        for module in modules.split():
            path = tmp / (module + ".lean")
            source = path.read_text("utf8")
            required = re.findall(r"^#print axioms ([\w.]+)$", source, re.M)
            declared = re.findall(r"^theorem (\w+)", source, re.M)
            assert sorted(declared) == sorted(s.split(".")[-1] for s in required), module
            out = execute("lean", "-o", module + ".olean", path.name).decode().splitlines()
            assert len(out) == len(required), (module, out[:2])
            for name, line in zip(required, out, strict=True):
                assert name not in names, name
                names.add(name)
                if line != f"'{name}' does not depend on any axioms":
                    match = re.fullmatch(re.escape(f"'{name}' depends on axioms: ") + r"\[([^\]]+)\]", line)
                    assert match and set(match[1].split(", ")) <= ALLOWED, line
            counts[module] = len(required)
            print(module, len(required), flush=True)

    def replay(module, dest):
        (tmp / dest).write_bytes(execute("lean", "--run", module + ".lean"))

    def write_json(filename, data):
        (tmp / filename).write_bytes(json.dumps(data, ensure_ascii=False).encode())

    print(execute("lean", "--version").decode().strip())
    assert json.loads(python("reuse")) == expected["reuse"]
    python("roles")
    build("Key Recheck Discover Cut Models Replay Chain61 Bridge")
    replay("Replay", "discover.log")
    python("discover")
    edges = json.loads(python("edges"))["counts"]["total"]
    assert (edges["queries"], edges["full"], edges["reduced"]) == (72, 2900, 833)
    print("Pairs", edges)
    assert json.loads((tmp / "summary.json").read_bytes()) == expected["discovery"]
    assert digest(tmp / "Generated.lean") == expected["anchors"]["Generated.lean"]
    build("Generated Repair Transport Growth Application Evaluate")
    (tmp / "boards.json").write_bytes(python("boards"))
    assert digest(tmp / "boards.json") == expected["anchors"]["boards.json"]
    (tmp / "prediction.json").write_bytes(python("detector", "boards.json", "challenge.json"))
    replay("Application", "application.log")
    replay("Evaluate", "evaluate.log")
    assert json.loads(python("compare")) == expected["transfer"]
    assert json.loads(python("growth"))["total"] == expected["growth"]

    build("Cover Joint Audit Verdict Examples External ReplayCases")
    replay("CoverageRun", "coverage.log")
    cover = json.loads(python("coverage"))
    assert {k: cover[k] for k in expected["coverage"]} == expected["coverage"]
    write_json("regression.json", cover["posthoc_scope_only"])
    early = python("legacy", "early.json")
    assert hashlib.sha256(early).hexdigest() == expected["anchors"]["early-answer"]
    with (tmp / "early.tsv").open(encoding="utf8") as f:
        yes = {r["id"] for r in csv.DictReader(f, delimiter="\t") if r["status"] == "明确处理"}
    assert len(yes) == 4 and {r["id"] for r in json.loads(early) if r["prediction"] == "yes"} == yes

    build("Forest Signed Envelopes Boundary Profile Reset")
    first = python("generate", "facts.json")
    assert hashlib.sha256(first).hexdigest() == expected["anchors"]["scope-answer"]
    (tmp / "prediction.json").write_bytes(first)
    frames = []
    for row in json.loads(first):
        flags = [str(int(t["off"])) + str(int(t["exempt"]))
                 for t in row["targets"] if t["kind"] == "money"]
        frames.append(" ".join([row["id"]] + flags))
    (tmp / "frames.tsv").write_bytes(("\n".join(frames) + "\n").encode())
    replay("ScopeRun", "scope.log")
    result = python("scope")
    (tmp / "audit.json").write_bytes(result)
    metrics = json.loads(result)
    delta = json.loads(python("diagnostic"))
    assert {k: [delta[k]["n"], delta[k]["errors"]] for k in expected["scope"]} == expected["scope"]
    assert delta["changed_real"] == []
    assert counts["Generated"] == 72 and len(names) == 259
    print("Transfer", expected["transfer"]["locked"], "growth", expected["growth"])
    print("Scope", metrics["scores"], "stress", expected["scope"])
    print("Theorems", len(names), "including R35/R61", counts["Forest"] + counts["Chain61"],
          "and generated", counts["Generated"])


if __name__ == "__main__":
    manifest()
    with tempfile.TemporaryDirectory(prefix="goals-") as directory:
        run(Path(directory))
