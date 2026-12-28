"""Run Lean's plan, conditional evaluation, then the all-target reference."""

import gzip
import hashlib
import json
import sys
from pathlib import Path

from build import lean, sha

if not __debug__:
    raise RuntimeError("Assertions required")


def run(out):
    out.mkdir(parents=True, exist_ok=True)
    records = {}
    lock = None
    for phase in ("plan", "inc", "ref"):
        path = out / (phase + ".tsv.gz")
        if phase != "plan":
            assert sha(out / "plan.tsv.gz") == lock
        code, s = lean(["--run", "TrialCmd.lean", phase])
        path.write_bytes(gzip.compress(s.encode("utf8"), mtime=0))
        if phase == "plan":
            lock = sha(path)
        records[phase] = dict(
            code=code,
            sha256=sha(path),
            text=hashlib.sha256(s.encode()).hexdigest(),
            rows=len(s.splitlines()),
        )
        print(phase, records[phase], flush=True)
        (out / "trials.json").write_text(json.dumps(records, indent=2) + "\n")


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve())
