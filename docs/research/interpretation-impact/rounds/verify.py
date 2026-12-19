"""Replay the published finite experiments and audit each Lean compilation unit."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AXIOM = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
ROUNDS = range(1, 37)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_inputs():
    seen = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        require(name not in seen, f"repeated input: {name}")
        seen.add(name)
        require(digest((ROOT / name).read_bytes()) == expected, f"modified input: {name}")
    inputs = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*")
              if p.is_file() and p.suffix in {".lean", ".json", ".py"}}
    require(seen == inputs, f"unlisted or missing inputs: {sorted(seen ^ inputs)}")


def units():
    plan = json.loads((ROOT / "plan.json").read_text(encoding="utf-8"))
    require(list(plan) == [f"{i:02}" for i in range(2, 37)], "expected rounds 02 to 36")
    groups, used = {}, set()
    for number, jobs in plan.items():
        require(jobs, f"empty round {number}")
        for i, parts in enumerate(jobs, 1):
            label = f"{number}-{i:02}"
            require(parts and len(parts) == len(set(parts)), f"empty or repeated input in {label}")
            groups[label] = parts
            used.update(parts)
    files = {f.relative_to(LEAN).with_suffix("").as_posix() for f in LEAN.rglob("*.lean")}
    require(used == files | {"importLean"}, "plan and Lean sources disagree")
    return groups


def source(parts):
    return "".join("import Lean\n" if part == "importLean" else
                   (LEAN / (part + ".lean")).read_text(encoding="utf-8") for part in parts)


def audit(job):
    label, parts = job
    text = source(parts)
    expected = dict((line, s.split()[2]) for line, s in enumerate(text.splitlines(), 1)
                    if s.startswith("#print axioms "))
    declarations = re.findall(r"^theorem\s+([^\s:]+)", text, re.M)
    require(len(declarations) == len(expected), f"{label} missing audit requests")
    proc = subprocess.run(["lean", "-j1", "--json", "--stdin"], cwd=ROOT, input=text.encode(),
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    names, output = set(), []
    for line in proc.stdout.decode().splitlines():
        msg = json.loads(line)
        pos, message = msg["pos"]["line"], msg["data"]
        require(msg["severity"] == "information", f"{label} line {pos}: {message}")
        if pos not in expected:
            output.append(message.replace("\r\n", "\n"))
            continue
        match = AXIOM.fullmatch(message)
        require(match, f"{label} line {pos}: unrecognized axiom report {message!r}")
        name, axioms = match.groups()
        query = expected.pop(pos)
        require(name == query or name.endswith("." + query), f"{label} expected {query}, got {name}")
        require(name not in names, f"{label} repeated audit of {name}")
        names.add(name)
        if axioms:
            extra = set(re.split(r",\s*", axioms)) - ALLOWED
            require(not extra, f"{label} {name} depends on {extra}")
    require(proc.returncode == 0 and not proc.stderr, f"{label} lean exit {proc.returncode}: {proc.stderr.decode()}")
    require(not expected, f"{label} missing axiom reports: {expected}")
    require(sorted(n.split(".")[-1] for n in names) == sorted(n.split(".")[-1] for n in declarations),
            f"{label} theorem names do not match audit reports")
    signature = digest(json.dumps([sorted(names), output], ensure_ascii=False).encode())
    return label, len(names), len(output), signature


def experiment(n):
    directory = "early" if n <= 15 else "middle" if n <= 26 else "late"
    subprocess.run([sys.executable, "-B", str(ROOT / directory / "run.py"), "--round", str(n)],
                   check=True, cwd=ROOT)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--round", type=int, choices=ROUNDS, dest="number", metavar="1..36")
    parser.add_argument("--jobs", type=int, default=2, help="parallel Lean processes (default 2)")
    parser.add_argument("--only", choices=["proofs", "experiments"])
    parser.add_argument("--emit", metavar="NN-NN", help="print one complete Lean input without running it")
    args = parser.parse_args()
    require(args.jobs > 0, "jobs must be positive")
    check_inputs()
    jobs = units()
    if args.emit:
        require(args.emit in jobs, f"unknown unit {args.emit}")
        sys.stdout.buffer.write(source(jobs[args.emit]).encode())
        return
    selected = [args.number] if args.number else ROUNDS
    if args.only != "proofs":
        for n in selected:
            experiment(n)
        print(f"PASS finite experiments: {len(selected)} rounds", flush=True)
    if args.only == "experiments":
        return
    # The first discussion was formalized in round 02.
    numbers = {max(n, 2) for n in selected}
    todo = [(k, parts) for k, parts in jobs.items() if int(k[:2]) in numbers]
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True)
    require(re.search(r"\bversion 4\.36\.0\b", version), f"expected Lean 4.36.0, got {version}")
    baseline = json.loads((ROOT / "expected.json").read_text(encoding="utf-8"))
    require(set(baseline) == set(jobs), "missing or unexpected baseline unit")
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for label, count, messages, sha in pool.map(audit, todo):
            require(baseline[label] == [count, messages, sha], f"{label} audit or output differs")
            print(f"{label} OK  audits={count}  observations={messages}", flush=True)
    print(f"PASS Lean: {len(todo)} units, including shared dependencies")


if __name__ == "__main__":
    main()
