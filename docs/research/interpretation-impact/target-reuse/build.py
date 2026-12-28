"""Build the isolated Std modules in dependency order. Network-free."""

import concurrent.futures as cf
import hashlib
import json
import os
import re
import subprocess as sp
import sys
import time
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")
ROOT = Path(__file__).resolve().parent
SRC = ROOT / "lean"
LIB = ROOT / ".lake/build/lib/lean"
VERSION = (ROOT / "lean-toolchain").read_text("utf-8").strip()
ENV = dict(os.environ, LEAN_PATH=str(LIB), LEAN_NUM_THREADS="2")
PINS = json.loads((ROOT / "inputs/pins.json").read_bytes())["inputs"]
SOURCES = {
    ".".join(f.relative_to(SRC).with_suffix("").parts): f for f in sorted(SRC.rglob("*.lean"))
}


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def inv(code):
    return re.findall(r"^(?:public )?import (\S+)", code, re.M)


def check():
    for m in PINS:
        assert sha(SOURCES[m["module"]]) == m["sha256"], m
        if m["upstream"] != "-":
            assert m["blob"] == m["upstream"]
    assert VERSION == "leanprover/lean4:v4.36.0"
    s = sp.check_output(["lean", "--version"], cwd=SRC, env=ENV).decode().strip()
    assert "version 4.36.0," in s, s
    for m, p in SOURCES.items():
        s1 = p.read_text("utf8")
        assert not re.search(r"\b(sorry|axiom|admit|native_decide|maxRecDepth)\b", s1), m
        assert p.is_relative_to(SRC) and not p.is_symlink()
        assert all(d in SOURCES or d.split(".")[0] in {"Init", "Lean", "Std"} for d in inv(s1)), m
    return s


def lean(args, strict=True):
    p = sp.run(
        ["lean", "-j2", *args], cwd=SRC, env=ENV, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=160
    )
    out = p.stdout.decode("utf8")
    if strict and (p.returncode or "warning:" in out or "error:" in out):
        raise RuntimeError(out[:4500])
    return p.returncode, out


def build(out):
    version = check()
    deps = {k: [i for i in inv(p.read_text("utf8")) if i in SOURCES] for k, p in SOURCES.items()}
    active = set(SOURCES)
    out.mkdir(parents=True, exist_ok=True)
    records = {}

    def one(name):
        src = SOURCES[name]
        obj = (LIB / src.relative_to(SRC)).with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        info = dict(name=name, source=sha(src), deps=deps[name], toolchain=version)
        assert not obj.exists(), obj
        code, log = lean(["-o", str(obj), str(src.relative_to(SRC))], False)
        if code or "warning:" in log or "error:" in log:
            print(name, log[:3200], flush=True)
            return dict(info, state="failed", code=code, log=log)
        return dict(info, state="checked", code=code)

    base = set(active)
    with cf.ThreadPoolExecutor(max_workers=4) as ex:
        while active:
            ready = sorted(
                n
                for n in active
                if all(d in records and records[d]["state"] != "failed" for d in deps[n])
            )
            if not ready:
                break
            for rec in ex.map(one, ready):
                records[rec["name"]] = rec
                active.remove(rec["name"])
    notes = dict(
        records=records,
        blocked=sorted(active),
        requested=sorted(base),
        cpus=sorted(os.sched_getaffinity(0)),
        timeUTC=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    )
    (out / "build.json").write_text(json.dumps(notes, indent=2, sort_keys=True) + "\n")
    print(
        {k: sum(r["state"] == k for r in records.values()) for k in ("checked", "failed")},
        "blocked",
        len(active),
    )
    if active or any(r["state"] == "failed" for r in records.values()):
        raise SystemExit(1)


if __name__ == "__main__":
    build(Path(sys.argv[1]).resolve())
