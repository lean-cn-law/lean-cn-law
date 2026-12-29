"""Rebuild the increment from fixed inputs without touching the checkout."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import runpy
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[3]
INPUTS = ROOT / "inputs"
PAIR = "CnLaw.Semantics.Constitutional.PeopleAssessors.RightsManagementAndGuarantees"
SOCIAL = "CnLaw.Findings.NationalAudit.Social"


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def read_at(root, name):
    path = root / name
    require(not path.is_symlink() and path.resolve().is_relative_to(root.resolve()), name)
    return path.read_bytes()


def checked(data, digest, what):
    require(sha256(data).hexdigest() == digest, f"source mismatch: {what}")
    return data.decode("utf-8")


def public_source(name, entry, folder):
    if folder is not None:
        data = read_at(folder, name)
    else:
        loc = entry["rev"] + ":" + entry["path"]
        result = sp.run(
            ["git", "--no-optional-locks", "cat-file", "blob", loc],
            cwd=REPO, capture_output=True, timeout=30,
            env=dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0"),
        )
        if result.returncode:
            raise RuntimeError(f"Missing {loc}. See replay.md for --source-dir.")
        data = result.stdout
    oid = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    require(oid == entry["blob"], f"wrong upstream blob: {name}")
    return checked(data, entry["sha256"], name)


def unique_replace(text, before, after, count=1):
    require(text.count(before) == count, f"unexpected match count for {before!r}")
    return text.replace(before, after)


def modules(folder):
    pins = json.loads(read_at(INPUTS, "sources.json"))

    def prior(entry):
        path, digest = entry
        return checked(read_at(REPO, path), digest, path)

    out = {k: prior(entry) for k, entry in pins["base"].items()}
    public = {k: public_source(k, v, folder) for k, v in pins["source"].items()}
    out["ReachBase"] = "\n".join(map(prior, pins["concat"]))
    out["CnLaw.Kernel.Organization"] = public["Organization.lean"]
    out[PAIR] = public["AssessNew.lean"]
    out["BeforeOriginal"] = public["AssessOld.lean"]
    out["BeforeAlias"] = unique_replace(out["BeforeOriginal"], PAIR, PAIR + "Prev", 2)
    out[SOCIAL] = prior(pins["social"])
    renamed = unique_replace(out[SOCIAL], SOCIAL, SOCIAL + "Tight", 2)
    out["Tight"] = unique_replace(renamed, "hireMonth + 1 ≤ m", "hireMonth + 1 < m")
    names = {p.stem for p in (ROOT / "lean").glob("*.lean")}
    require(names == set(pins["study"]) and not names.intersection(out), "study modules")
    for name in sorted(names):
        data = read_at(ROOT / "lean", name + ".lean")
        out[name] = checked(data, pins["study"][name], name)
        forbidden = r"\b(sorry|axiom|admit|native_decide|maxRecDepth|unsafe|partial)\b"
        require(not re.search(forbidden, out[name]), name)

    template = prior(pins["template"])

    def inspector(roots):
        imports = "\n".join("import " + root for root in sorted(roots))
        code = unique_replace(template, "import Suite\nimport Trial", imports)
        return unique_replace(code, "@ROOTS@", ", ".join(chr(96) + m for m in sorted(roots)))

    # Separate environments so that the two original names never collide.
    alias = {"BeforeOriginal", "AliasMatch"}
    out["Inspect"] = inspector(set(out) - alias)
    out["InspectAlias"] = inspector(alias | {"BeforeAlias"})
    return out, prior(pins["toolchain"])


def compile_all(work, code, toolchain, jobs):
    lib = work / "lib"
    lib.mkdir()
    (work / "lean-toolchain").write_text(toolchain, encoding="utf-8")
    env = dict(os.environ, LEAN_PATH=str(lib), LEAN_NUM_THREADS="2")
    version = sp.check_output(["lean", "--version"], env=env, cwd=work, text=True)
    require("version 4.36.0," in version, version)
    print(version.strip(), flush=True)
    deps = {}
    for name, body in sorted(code.items()):
        require(re.fullmatch(r"\w+(\.\w+)*", name), name)
        rel = name.replace(".", "/")
        src = work / (rel + ".lean")
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_bytes(body.encode())
        (lib / rel).parent.mkdir(parents=True, exist_ok=True)
        imports = set(re.findall(r"^\s*import\s+([\w.]+)", body, re.M))
        for dep in imports - code.keys():
            require(dep.split(".")[0] in {"Init", "Lean", "Std"}, (name, dep))
        deps[name] = imports & code.keys()

    def build(name):
        rel = name.replace(".", "/")
        obj = Path("lib") / (rel + ".olean")
        p = sp.run(
            ["lean", "-j2", "-o", str(obj), rel + ".lean"],
            cwd=work, env=env, text=True, timeout=300, stdin=sp.DEVNULL,
            stdout=sp.PIPE, stderr=sp.STDOUT,
        )
        if p.returncode or not (work / obj).is_file() or re.search(
            r"\b(?:error|warning)(?:\([^)]*\))?:", p.stdout
        ):
            raise RuntimeError((name, p.returncode, p.stdout[:1200], p.stdout[-1200:]))
        return name, p.stdout

    logs = {}
    with ThreadPoolExecutor(jobs) as pool:
        while deps:
            ready = [n for n, needs in deps.items() if needs <= logs.keys()]
            require(ready, ("cyclic imports", sorted(deps)))
            for name, log in pool.map(build, ready):
                logs[name] = log
                del deps[name]
    return logs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, help="directory with the three pinned Git blobs")
    parser.add_argument("--jobs", type=int, choices=(1, 2, 3), default=3)
    args = parser.parse_args()
    require(__debug__ and sys.flags.dont_write_bytecode, "run with -I -B, without -O")
    code, toolchain = modules(args.source_dir)
    with tempfile.TemporaryDirectory(prefix="live-reuse-") as path:
        logs = compile_all(Path(path), code, toolchain, args.jobs)
    print("Compiled modules including inspectors:", len(logs))
    for script in ("audit", "checks", "finite"):
        runpy.run_path(str(ROOT / (script + ".py")))["verify"](logs)


if __name__ == "__main__":
    main()
