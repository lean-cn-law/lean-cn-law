"""Replay the S series or rebuild the joint proof graph in a fresh directory.

The two Lean contexts share neither search paths nor compiled objects. Files found
in the current checkout are accepted only at the recorded digest. Pinned Git
objects or an explicit source root may supply different historical versions.
"""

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
PROJECT = ROOT.parents[3]
REVISIONS = {
    "R": "61becec959dd35d911d13497f4f50eb1cc30fe45",
    "S": "1a9b01675ac97c30cf56b7ec89382df30d3f6bff",
}
HISTORICAL = {
    "rounds": "e6551104ac4244262f42e4d20fb4406dcb5e1b49b61c6e45c4632188391fabe7",
    "evidence": "bd9455afa8bfdbfb108acd96a3efdf5a121dcedff14422bbdd7556503d6bee11",
}


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def table(p):
    with p.open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def read_json(p):
    return json.loads(p.read_bytes())


def save(p, data):
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(data)


def checked(entries, base):
    found = set()
    for line in entries.decode().splitlines():
        expected, rel = line.split("  ", 1)
        file = base / rel
        require(rel not in found and file.resolve().is_relative_to(base.resolve()), rel)
        require(digest(file.read_bytes()) == expected, f"source changed: {rel}")
        found.add(rel)
    return found


def check_index():
    named = checked((ROOT / "SHA256SUMS").read_bytes(), ROOT)
    current = {
        x.relative_to(ROOT).as_posix()
        for x in ROOT.rglob("*")
        if x.is_file() and "__pycache__" not in x.parts and x.name != "SHA256SUMS"
    }
    require(named == current, sorted(named ^ current))
    print("Verified", len(named), "publication files.", flush=True)


def get_dependency(symbol, path, expected, override):
    require(path.startswith("CnLaw/") and path.endswith(".lean") and ".." not in path, path)
    src = override if override else PROJECT
    p = src / path
    if p.is_file():
        raw = p.read_bytes()
        if digest(raw) == expected:
            return raw
    # Explicit roots are strict. An invalid override must never select another source.
    require(override is None, f"missing or incorrect {symbol} dependency: {path}")
    commit = REVISIONS[symbol]
    cmd = ["git", "-C", str(PROJECT), "cat-file", "blob", commit + ":" + path]
    result = subprocess.run(
        cmd, capture_output=True, env={**os.environ, "GIT_NO_LAZY_FETCH": "1"}
    )
    require(
        result.returncode == 0 and digest(result.stdout) == expected,
        f"Need {path} at {commit}. Supply --{symbol.lower()}-root or fetch that commit first.",
    )
    return result.stdout


def materialize(work, args):
    ref = work / "refR"
    for folder, checksum in HISTORICAL.items():
        src = ROOT.parent / folder
        manifest = (src / "SHA256SUMS").read_bytes()
        require(digest(manifest) == checksum, "Changed historical manifest: " + folder)
        for rel in checked(manifest, src):
            if rel.endswith((".lean", ".tsv", ".json")):
                save(ref / folder / rel, (src / rel).read_bytes())
    # One edition per context. Never put both Organization.olean files in one directory.
    dest = {"R": ref, "S": work / "refS/lean"}
    sources = table(ROOT / "sources.tsv")
    units = {}
    for source in sources:
        region, name, checksum = source["context"], source["path"], source["sha256"]
        raw = get_dependency(
            region, name, checksum, args.r_root if region == "R" else args.s_root
        )
        save(dest[region] / name, raw)
        if region == "S":
            units[name[:-5].replace("/", ".")] = ("lean/" + name, checksum)
    require(len(sources) == 79 and len(units) == 69, "Incomplete source map")
    catalog = table(ROOT / "targets.tsv")
    names = [entry["name"] for entry in catalog]
    require(len(names) == len(set(names)) == 951, "Incomplete S index")
    queries = read_json(ROOT / "queries.json")
    for item in table(ROOT / "modules.tsv"):
        m, rel, origin = item["module"], item["original"], item["source"]
        require(m not in units and rel.endswith("/" + m + ".lean") and ".." not in rel, m)
        if origin == "recipe":
            data = recipe(m, ref)
        elif origin == "queries":
            q = queries[m]
            data = (
                "\n".join("import " + s for s in q["imports"])
                + "\n\n"
                + "".join("#print axioms " + names[i] + "\n" for i in q["targets"])
            ).encode()
        else:
            p = (ROOT / origin).resolve()
            require(p.is_relative_to(ROOT.parent) and p.suffix == ".lean", origin)
            data = p.read_bytes()
        require(digest(data) == item["sha256"], m)
        save(work / "refS" / rel, data)
        units[m] = (rel, item["sha256"])
    require(len(units) == 199, "Incomplete S module list")
    with (work / "s-units.tsv").open("w", encoding="utf-8", newline="") as f:
        out = csv.writer(f, delimiter="\t", lineterminator="\n")
        out.writerow(["module", "file", "sha256"])
        for name, (path, checksum) in sorted(units.items()):
            out.writerow([name, path, checksum])
    with (work / "refS/complete.tsv").open("w", encoding="utf-8", newline="") as f:
        keys = ["name", "kind", "origins", "file", "line", "sha256", "axioms", "S7_value_path"]
        out = csv.DictWriter(f, fieldnames=keys, delimiter="\t", lineterminator="\n")
        out.writeheader()
        for row in catalog:
            path, checksum = units[row.pop("module")]
            out.writerow(dict(row, file=path, sha256=checksum))


def recipe(module, ref):
    if module == "Prior48":
        return b"import Minimum47\n" + (ref / "rounds/lean/15/Adaptive.lean").read_bytes() + b"\n"
    require(module == "Bases47", module)
    pieces = [
        "rounds/lean/15/Obs.lean",
        "rounds/lean/15/Minimum.lean",
        "rounds/lean/19/Cover.lean",
        "rounds/lean/28/Search.lean",
        "evidence/lean/38/Fault.lean",
        "evidence/lean/39/Observation.lean",
    ]
    return b"import Std\n" + b"".join((ref / p).read_bytes() + b"\n" for p in pieces)


def verify_replay(work):
    guarded = {
        "menus/Cases637.lean": "dcac884fcbd32b2a9afb53992c9352930b443be5ff09cb3d42ed85c2510d5f43",
        "guards/Contrasts637.lean": "6bc7ad0f4cc85415e295f094a5d4d674388ea744da9953a48cbbe17765636944",
    }
    for path, expected in guarded.items():
        require(digest((work / "result" / path).read_bytes()) == expected, path)
    checks = read_json(work / "result/guards/summary.json")
    require(checks["guards"] == 87 and checks["testedMasks"] == 81, "retirement controls")
    require(
        checks["inferredFromNegativeRows"]["eligible"] == ["A09", "ENG06"],
        "wrong exclusion control",
    )


def verify_graph(work):
    result = work / "result"
    measures = read_json(result / "audit/summary.json")
    totals = measures["totals"]
    require(
        [totals[k] for k in ("size", "thm", "instances", "aliases", "theoremForms")]
        == [5272, 5262, 7136, 40, 5228],
        "catalog accounting",
    )
    require(
        totals["direct"]["edges"] == 5333 and totals["foldedInclusive"]["edges"] == 5803,
        "proof dependencies",
    )
    for kind, sent, missing in (("direct", 2798, 793), ("foldedInclusive", 2930, 833), ("type", 76, 0)):
        require(
            (totals[kind]["senders"], totals[kind]["absent"]) == (sent, missing),
            f"distinct sources and those absent from the old index: {kind}",
        )
    require(measures["inS"] == 119 and measures["newS"]["size"] == 832, "procurement scope")
    require(measures["unresolvedFoldNames"] == 0, "unresolved folded reference")

    def select(filename, keys, accept):
        return sorted(
            tuple(x[k] for k in keys.split()) for x in table(result / filename) if accept(x)
        )

    def compare(name, items):
        require(sorted(tuple(x.values()) for x in table(ROOT / name)) == items, name)

    compare(
        "duplicates.tsv",
        select(
            "audit/positions.tsv",
            "proofGroup registration elaborated origin line",
            lambda x: x["proofGroup"] != "-",
        ),
    )
    compare(
        "distinct.tsv",
        select(
            "audit/pairs.tsv",
            "left right name1 name2",
            lambda x: x["classification"] == "statement-only",
        ),
    )
    compare(
        "corrections.tsv",
        select(
            "links/historical-corrected.tsv",
            "from kind attributed resolved witness path",
            lambda x: x["corrected"] == "1",
        ),
    )
    paths = read_json(result / "links/summary.json")
    require(paths["namedOldAnchors"] == 62 and paths["kernelContexts"] == 92, "import paths")
    entries = table(result / "proofs/names.tsv") + table(result / "guardProofs/names.tsv")
    expected = table(ROOT / "kernel.tsv")
    require(
        sorted(tuple(e.values()) for e in entries)
        == sorted(tuple(e.values())[1:] for e in expected),
        "joint context, name, source, line or axiom mismatch",
    )
    require(
        len(entries) == 92
        and len({e["name"] for e in entries}) == 81
        and sum(e["axioms"] == "-" for e in entries) == 20,
        "kernel accounting",
    )
    require(
        all(
            set(e["axioms"].split(",")) <= {"-", "Classical.choice", "Quot.sound", "propext"}
            for e in entries
        ),
        "kernel axiom outside whitelist",
    )
    deps = read_json(result / "procurement-axioms.json")
    require(len(deps) == 951 and sum(not v for v in deps.values()) == 157, "S declarations")
    print(
        "Joint audit PASS: 5,262 theorem positions, 5,228 structural classes, "
        "81 kernel names in 92 positions, 285 Lean guards.",
        flush=True,
    )


def run(work, args):
    env = {**os.environ, "AUDIT_JOBS": str(args.jobs), "LEAN_NUM_THREADS": "1"}
    for var in ["LEAN_PATH", "LEAN_SRC_PATH", "PYTHONPATH", "PYTHONOPTIMIZE"]:
        env.pop(var, None)

    def command(cmd):
        print("+", " ".join(cmd), flush=True)
        subprocess.run(cmd, cwd=work, env=env, check=True, stdin=subprocess.DEVNULL)

    def python(script):
        command([sys.executable, "-I", "-B", script + ".py"])

    for f in (ROOT / "audit").iterdir():
        if f.is_file() and f.suffix in {".py", ".lean"}:
            shutil.copyfile(f, work / f.name)
    shutil.copytree(ROOT / "data", work / "data")
    python("replay")
    python("retire")
    verify_replay(work)
    shutil.copytree(ROOT / "a06", work / "a06")
    python("withdrawal")
    print("S1–S7 finite replay PASS. The guard sources match both frozen digests.", flush=True)
    if not args.proofs:
        return
    require(sys.platform == "linux", "Use Linux/WSL2 for the Lean object audit")
    shutil.copytree(ROOT / "kernel", work / "kernel")
    materialize(work, args)
    python("build_units")
    command(["lean", "-j1", "-c", "work/Walk.c", "Walk.lean"])
    command(["leanc", "-O2", "-o", "work/walk", "work/Walk.c"])
    for name in ["scan", "join", "proofs", "guardcheck", "connect"]:
        python(name)
    verify_graph(work)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--proofs",
        action="store_true",
        help="also compile, inspect and link R and S in isolated Lean contexts",
    )
    parser.add_argument(
        "--r-root", type=Path, help="read fixed R dependencies here, without Git fallback"
    )
    parser.add_argument(
        "--s-root", type=Path, help="read fixed S dependencies here, without Git fallback"
    )
    parser.add_argument("--jobs", type=int, choices=range(1, 7), default=3)
    parser.add_argument(
        "--output",
        type=Path,
        help="keep intermediate objects and tables in a new directory outside the checkout",
    )
    args = parser.parse_args()
    require(__debug__ and sys.version_info >= (3, 11), "Use Python >=3.11 without -O")
    check_index()
    if args.output:
        work = args.output.resolve()
        require(not work.is_relative_to(PROJECT), "Output must be outside the repository")
        work.mkdir(parents=True, exist_ok=False)
        run(work, args)
    else:
        with tempfile.TemporaryDirectory(prefix="interpretation-audit-") as tmp:
            run(Path(tmp), args)


if __name__ == "__main__":
    main()
