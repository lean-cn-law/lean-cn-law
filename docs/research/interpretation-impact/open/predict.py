"""Preregistered three partial observations. No case labels, lookups or tuning."""
from itertools import product
import json
from pathlib import Path
import sys

def run(rows):
    assert isinstance(rows, list) and rows
    seen = set()
    out = []
    for row in rows:
        assert set(row) == {"id", "domain", "bits"}
        token = row["id"]
        assert isinstance(token, str) and token and token not in seen
        seen.add(token)
        assert row["domain"] in ("L", "A", "C")
        bits = row["bits"]
        assert isinstance(bits, str) and len(bits) == 3 and set(bits) <= set("01?")
        worlds = list(product(*["01" if x == "?" else x for x in bits]))
        def call(indices):
            answers = {all(w[i] == "1" for i in indices) for w in worlds}
            return "yes" if answers == {True} else "no" if answers == {False} else "unknown"
        out.append(dict(id=token, pred=call(range(3)),
                        drop=[call([i for i in range(3) if i != j]) for j in range(3)]))
    return sorted(out, key=lambda x:x["id"])

if __name__ == "__main__":
    if not __debug__: raise SystemExit("assertions required")
    print(json.dumps(run(json.loads(Path(sys.argv[1]).read_bytes())), ensure_ascii=False, sort_keys=True, indent=2))
