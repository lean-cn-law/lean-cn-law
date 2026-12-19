#!/usr/bin/env python3
"""Synthetic whole-catalogue benchmark; excludes Lean startup and dependency analysis."""

import argparse
import json
import random
from pathlib import Path
import subprocess
import sys
import tempfile
import time

SCRIPTS = Path(__file__).resolve().parents[2] / "scripts"
sys.path.insert(0, str(SCRIPTS))
from term_binding_index import binding_reader

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--records", type=int, default=125_000)
args = parser.parse_args()
if args.records < 1:
    parser.error("records must be positive")
revision = "c" * 40
mib = 1024 ** 2
with tempfile.TemporaryDirectory(prefix="cnlaw-full-catalogue-scale-") as temp:
    root = Path(temp)
    source, database = root / "full.json", root / "catalogue.sqlite"
    salt = random.Random(87)
    with source.open("w", encoding="utf-8") as f:
        f.write('{"commit":'+json.dumps(revision)+',"dirty":false,"modules":["CnLaw"],"entries":[')
        for i in range(args.records):
            if i:
                f.write(",")
            f.write(json.dumps({
                "id": f"CnLaw.Department{i//1000}.Term{i}",
                "term": f"术语{i}",
                "reuse": {"import": f"import CnLaw.Department{i//1000}"},
                "models": [{"source": "cn_01_001:2018-03-11:1:1",
                            "explanation": "原文、相关法源与解释。" * 27 + salt.randbytes(64).hex()}],
            }, ensure_ascii=False))
        f.write('],"fieldReferences":[],"lexicalDefinitions":[],"nodeCompetitionProofs":[]}')
    source_size = source.stat().st_size / mib
    program = """import resource,sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
from term_binding_index import build
build(Path(sys.argv[2]), Path(sys.argv[3]), sys.argv[4])
print(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
"""
    start = time.perf_counter()
    rss = int(subprocess.check_output([sys.executable, "-c", program, str(SCRIPTS),
                                      str(source), str(database), revision], text=True))
    elapsed = time.perf_counter() - start
    source.unlink()  # Both lookups must work without retaining the exchange JSON.
    selected = random.Random(19)
    start = time.perf_counter()
    with binding_reader(database, revision) as reader:
        for _ in range(2000):
            i = selected.randrange(args.records)
            assert reader.resolve(f"Term{i}") == f"CnLaw.Department{i//1000}"
        assert reader.matching_snapshot(f"术语{args.records - 1}")["entries"][0]["models"]
    lookup_time = 1000 * (time.perf_counter() - start)
    divisor = mib if sys.platform == "darwin" else 1024
    print(f"{args.records:,} synthetic records: JSON {source_size:.1f} MiB, "
          f"SQLite {database.stat().st_size/mib:.1f} MiB; import {elapsed:.2f}s, "
          f"peak import process RSS {rss/divisor:.1f} MiB; "
          f"2,000 module lookups + one rich lookup {lookup_time:.1f}ms")
