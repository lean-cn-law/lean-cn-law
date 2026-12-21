"""Walk one imported module at a time. No co-loading unrelated public exercises."""

import gzip
import hashlib
import json
import os
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

P = Path(__file__).resolve().parent
os.chdir(P)


def read(q):
    return json.loads(Path(q).read_bytes())


def sha(b):
    return hashlib.sha256(b).hexdigest()


def pack(v):
    return json.dumps(v, ensure_ascii=False, separators=(",", ":")).encode()


def fp(x):
    return sha(pack(x))


def readD(src, target):
    m, n, k, attr, roots, arena, t, b, o = src
    assert m == target[2:], (m, target)
    assert k != "ax", (target, n)
    tree = []
    for i, (tag, x, kids) in enumerate(arena):
        assert tag not in ("fvar", "mvar")
        if tag in ("c", "sort"):
            assert not any(v in str(x[1:] if tag == "c" else x) for v in ["unbound:", "mvar:"])
        tree.append(fp([tag, x, [tree[j] for j in kids]]))
    typ = fp([attr[0], tree[roots[0]]])
    body = fp([attr[0], [tree[z] for z in roots[1:]]]) if len(roots) > 1 else "-"

    def ref(xs):
        return sorted(set(target[:2] + owner + "|" + dep for dep, owner in xs))

    return [n, k, attr, typ, body, ref(t), ref(b), ref(o), len(arena)]


def scan(key):
    w = Path("work") / key[0]
    m = key[2:]
    obj = w / (m.replace(".", "/") + ".olean")
    assert sha(obj.read_bytes()) == units[key]["object"], m
    ident = fp([version, units[key]["key"], units[key]["object"], key])

    command = [str(P / "work/walk"), m]
    begin = time.time()
    proc = subprocess.Popen(
        command,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        env=dict(os.environ, LEAN_PATH=str(w.resolve()), LEAN_NUM_THREADS="1"),
    )
    dig = hashlib.sha256()
    items = []
    maxsize = 0
    try:
        for line in proc.stdout:
            dig.update(line)
            maxsize = max(maxsize, len(line))
            items.append(readD(json.loads(line), key))
        errors = proc.stderr.read().decode()
        rc = proc.wait(timeout=100)
        assert not rc and not errors, (key, rc, errors[:450])
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()
    record = dict(
        ident=ident,
        seconds=round(time.time() - begin, 3),
        maxsize=maxsize,
        raw=dig.hexdigest(),
        rc=rc,
        items=items,
    )

    return record


def run():
    started = time.time()
    bad = {}
    stats = {}
    size = 0
    rows = 0
    with (
        ThreadPoolExecutor(min(5, int(os.environ["AUDIT_JOBS"]))) as pool,
        gzip.GzipFile("result/ast.ndjson.gz", "wb", compresslevel=6, mtime=0) as out,
    ):
        futures = {k: pool.submit(scan, k) for k in sorted(units)}
        for key, f in futures.items():
            try:
                record = f.result()
                data = record.pop("items")
                stats[key] = dict(record, count=len(data))
                for item in data:
                    line = pack([key, *item]) + b"\n"
                    out.write(line)
                    size += len(line)
                    rows += 1
                if len(stats) % 100 == 0:
                    print(len(stats), rows, flush=True)
            except Exception as e:
                bad[key] = repr(e)
                if len(bad) < 5:
                    print(key, repr(e)[:600], flush=True)
    print(
        "parsed",
        len(stats),
        "failed",
        len(bad),
        "rows",
        rows,
        "bytes",
        size,
        "seconds",
        round(time.time() - started, 2),
        flush=True,
    )
    Path("result/scan.json").write_bytes(
        pack(
            dict(
                program=version,
                tool=sha((P / "work/walk").read_bytes()),
                bad=bad,
                rows=rows,
                modules=stats,
                sha256=sha(Path("result/ast.ndjson.gz").read_bytes()),
            )
        )
        + b"\n"
    )
    assert not bad


if __name__ == "__main__":
    version = fp([sha(Path(k).read_bytes()) for k in ["Walk.lean", "scan.py"]])
    units = read("result/units.json")["results"]
    assert len(units) == 653

    run()
