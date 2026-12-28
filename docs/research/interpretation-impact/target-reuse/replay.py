"""Rebuild the study without network access or changes in the checkout."""

import argparse
import concurrent.futures
import gzip
import hashlib
import json
import os
import runpy
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[3]
EARLIER = ROOT.parent / "impact"
WAVES = [
    ("build",),
    ("audit", "trials", "mask", "cases"),
    ("independent", "partitions", "narrow", "revocations"),
    ("words",),
]


def load(p):
    return json.loads(p.read_bytes())


def digest(data):
    return hashlib.sha256(data).hexdigest()


def stage(work, expected):
    def copy(src, dest, required):
        assert src.resolve().is_relative_to(REPO) and not src.is_symlink(), src
        assert dest.resolve().is_relative_to(work) and not dest.exists(), dest
        data = src.read_bytes()
        if digest(data) != required:
            raise ValueError(f"source digest mismatch: {src.name}")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)

    shared = {
        "reference.py": EARLIER / "reference.py",
        "generate.py": EARLIER / "inputs/generate.py",
        "lean-toolchain": REPO / "lean-toolchain",
    }
    for name, pin in expected["inputs"].items():
        copy(shared.get(name, ROOT / name), work / name, pin)
    scripts = {j for wave in WAVES for j in wave if j != "mask"}
    for job in scripts:
        src = ROOT / (job + ".py")
        assert src.is_file() and not src.is_symlink()
        (work / src.name).write_bytes(src.read_bytes())
    # Same input generator as the age-impact study, without invoking its build.
    (work / "inputs/grid.json").write_bytes(runpy.run_path(str(work / "generate.py"))["encode"]())
    deps = load(work / "inputs/pins.json")["inputs"]
    assert len(deps) == 15
    for dep in deps:
        out = work / "lean" / (dep["module"].replace(".", "/") + ".lean")
        copy(REPO / dep["path"], out, dep["sha256"])
    assert len(list((work / "lean").rglob("*.lean"))) == 37
    actual = {p.relative_to(ROOT).as_posix() for p in (ROOT / "lean").rglob("*.lean")}
    assert actual == {f for f in expected["inputs"] if f.startswith("lean/")}


def check(out, expected):
    build = load(out / "build.json")
    assert len(build["records"]) == 37 and not build["blocked"]
    assert all(r["state"] == "checked" and r["code"] == 0 for r in build["records"].values())
    for name, pin in expected["reports"].items():
        data = (out / name).read_bytes()
        if name.endswith(".gz"):
            data = gzip.decompress(data)
        if name == "narrow.json":
            data = json.dumps(json.loads(data)["stats"], sort_keys=True).encode()
        assert digest(data) == pin, ("replay differs", name)
    rows = (out / "proofs.tsv").read_bytes().splitlines(keepends=True)
    public = [r for r in rows[1:] if r.startswith(b"new\t")]
    assert len(rows) == 267 and len(public) == 136
    assert (ROOT / "proofs.tsv").read_bytes() == rows[0] + b"".join(public)
    assert (ROOT / "split53.tsv").read_bytes() == (out / "split53.tsv").read_bytes()
    base = load(out / "cross.json")["totals"]
    refined = load(out / "narrow.json")["stats"]
    gained = sum(e["additional_discharge"] for e in refined.values())
    calls = sum(e["calls"] for e in base.values()) - gained
    reuse = sum(e["copies"] for e in base.values()) + gained
    assert (gained, calls, reuse) == (2770, 33106, 45591)
    assert sum(e["changes"] for e in base.values()) == calls
    assert (
        sum(e["queries"] for e in load(out / "revocation.json")["by_profile"].values()) == 13955
    )
    print("PASS: 37 modules, 136 new / 130 imported theorems, 78 body links.")
    print("PASS: 78697 pairs, 45591 value reuses, 33106 calls, 13955 synthetic withdrawals.")
    print("PASS: 1233 partial observations, 53 still ambiguous after excluding the old value.")
    print(
        "Historical workbench projections and arithmetic only. No timing run or opinion transfer."
    )


def run():
    if not __debug__ or sys.platform != "linux" or sys.version_info < (3, 10):
        raise SystemExit("Use Linux with Python 3.10+ and assertions enabled.")
    expected = load(ROOT / "expected.json")
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument(
        "--show", choices=sorted(expected["reports"]), help="also print one generated table"
    )
    args = arg.parse_args()
    with tempfile.TemporaryDirectory(prefix="target-reuse-") as tmp:
        work = Path(tmp)
        stage(work, expected)
        out = work / "results"
        out.mkdir()
        env = dict(
            os.environ, PYTHONNOUSERSITE="1", PYTHONDONTWRITEBYTECODE="1", LEAN_NUM_THREADS="2"
        )
        for key in (
            "LEAN_PATH",
            "LEAN_SRC_PATH",
            "PYTHONPATH",
            "PYTHONHOME",
            "PYTHONOPTIMIZE",
            "PYTHONSAFEPATH",
        ):
            env.pop(key, None)

        def step(job):
            mask = (
                "from build import lean;from pathlib import Path;import sys;"
                "(Path(sys.argv[1])/'mask.tsv').write_text(lean(['--run','MaskTrial.lean'])[1])"
            )
            argv = ["-c", mask] if job == "mask" else [job + ".py"]
            proc = subprocess.run(
                [sys.executable, "-E", "-s", "-B", *argv, str(out)],
                cwd=work,
                env=env,
                timeout=420,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            if proc.returncode:
                raise RuntimeError(
                    job + " failed\n" + proc.stdout.decode("utf8", "replace")[-3000:]
                )
            print(job, "checked", flush=True)

        for wave in WAVES:
            with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
                list(pool.map(step, wave))
        check(out, expected)
        if args.show:
            data = (out / args.show).read_bytes()
            if args.show.endswith(".gz"):
                data = gzip.decompress(data)
            print(data.decode("utf8"), end="")


if __name__ == "__main__":
    run()
