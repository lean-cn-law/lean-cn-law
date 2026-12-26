"""Follow actual proofs without making calls cross incompatible historical contexts.
The positional correction below is an overlay. Original attributed links remain archived."""

import csv
import gzip
import hashlib
import json
import os
from collections import Counter, deque
from pathlib import Path

P = Path(__file__).resolve().parent
os.chdir(P)
rt = Path("result")
d = rt / "audit"
z = rt / "links"
z.mkdir(parents=True, exist_ok=True)


def load(p):
    return json.loads(Path(p).read_bytes())


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def tab(file):
    return list(csv.DictReader(open(file, encoding="utf-8-sig", newline=""), delimiter="\t"))


def t(f):
    return tab(d / (f + ".tsv"))


def write(n, h, v):
    with (z / n).open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(h.split())
        w.writerows(v)


rr = {q["registration"]: q for q in t("positions")}
stage = {v["root"]: v["family"] for v in rr.values()}
old = t("historical")
assert len(old) == 2932
actual = {(q["from"], q["to"]): q for q in t("value-edges")}


def overlay(x):
    a, b = x["from"], x["to"]
    k = b
    if x["now"] == "not-recovered":
        assert b == "R16-e0c17f52f2"
        k = "R15-6403d38e0a"
        assert rr[k]["proofGroup"] == rr[b]["proofGroup"] != "-"
    e = actual[a, k]
    assert (int(e["depth"]) == 1) == (x["then"] == "direct")
    if k != b:
        assert e["mapping"] == "source" and e["contexts"] == e["total"]
    return [
        a,
        x["then"],
        b,
        k,
        int(k != b),
        e["mapping"],
        e["contexts"],
        e["total"],
        e["witness"],
        e["path"],
    ]


data = list(map(overlay, old))
assert sum(q[4] for q in data) == 3
write(
    "historical-corrected.tsv",
    "from kind attributed resolved corrected mapping contexts total witness path",
    data,
)
assert sha(rt / "ast.ndjson.gz") == load(rt / "scan.json")["sha256"]
# value references only: for the type closure or the recursor metadata see the source DAG
arcs = {}
typ = {}
kinds = {}
byname = {}
with gzip.open(rt / "ast.ndjson.gz", "rt", encoding="utf-8") as f:
    for line in f:
        mod, n, k, attr, t0, v0, sig, body, aux, size = json.loads(line)
        key = mod + "|" + n
        arcs[key] = body
        typ[key] = sig
        kinds[key] = k
        if mod.startswith("S/"):
            byname[n] = key
assert len(arcs) == 86599


def walk(xs, adj):
    parent = {x: None for x in sorted(xs)}
    q = deque(parent)
    while q:
        v = q.popleft()
        for a in adj[v]:
            if a not in parent:
                parent[a] = v
                q.append(a)
    return parent


def chain(parent, x):
    out = [x]
    while parent[out[-1]] is not None:
        out.append(parent[out[-1]])
    return ">".join(reversed(out))


def flat(parent, whitelist):
    return {w: chain(parent, w) for w in sorted(set(parent) & set(whitelist))}


rEvidence = {q["Scontext"]: q for q in t("R-in-S")}
sEvidence = {q["root"]: k for k, q in rr.items() if k.startswith("S:")}
roots = {f"S{i}": sorted(k for k in sEvidence if stage[k] == f"S{i}") for i in range(1, 8)}
roots["ALL"] = sum(roots.values(), [])
assert len(roots["ALL"]) == 832
calls = []
metrics = []
adj = {}
for start, ls in roots.items():
    parent = walk(ls, arcs)
    x = flat(parent, rEvidence)
    for n, p in x.items():
        calls.append((start, n, rEvidence[n]["Rpositions"], p))
    c = Counter(stage[n] for n in set(parent) & set(sEvidence))
    metrics.append(
        [
            start,
            len(ls),
            len(parent),
            len(x),
            sum(n in sEvidence for n in x),
            *[c["S" + str(i)] for i in range(1, 8)],
            c["S-prior"],
        ]
    )
    assert start != "S7" or len(x) == 1
write("S-to-R.tsv", "startingAt inS RregisteredAt concretePath", calls)
write(
    "stage-reach.tsv",
    "roots count reached Rmatches alsoRegisteredInS S1 S2 S3 S4 S5 S6 S7 prior",
    metrics,
)
# Overlay the NEW kernel. Old proof symbols resolve to the exact unit whose object file was imported.
hist = load(rt / "proofs/runs.json")
extra = load(rt / "guardProofs/runs.json")
assert extra["checked"] == sha(rt / "proofs/runs.json")
newNames = {}
terms = set()


def tag(c, m, n):
    if m in hist["loaded"][c]:
        return hist["loaded"][c][m]["source"] + "|" + n
    return "K" + c + "/" + m + "|" + n


for group in ["proofs", "guardProofs"]:
    for t0 in tab(rt / group / "names.tsv"):
        q = tag(t0["context"], t0["module"], t0["name"])
        newNames[q] = t0
        arcs[q] = []
        typ[q] = []
    for e in tab(rt / group / "edges.tsv"):
        s1 = tag(e["context"], e["module"], e["caller"])
        s2 = tag(e["context"], e["imported"], e["callee"])
        for v in (s1, s2):
            if v[0] in "RS":
                assert v in arcs, v
            else:
                arcs.setdefault(v, [])
                typ.setdefault(v, [])
        if e["kind"] == "value":
            arcs[s1].append(s2)
        elif e["kind"] == "type":
            typ[s1].append(s2)
assert len(newNames) == 92
# This path index is not an alias resolver. Only recorded source anchors
# or exact R-in-S context matches are named as such.
anch = {q["occurrence"]: q["registration"] for q in t("instances")}
target = dict(anch)
target.update({o: k for o, k in newNames.items()})
joins = []
runs = []
spans = set()
for k, x in sorted(newNames.items()):
    parent = walk([k], arcs)
    pts = flat(parent, anch)
    terms = flat(parent, newNames)
    oldR = flat(parent, rEvidence)
    for n, p in sorted({**pts, **terms, **oldR}.items()):
        if k == n:
            continue
        joins.append(
            (k, n, anch.get(n, "-"), rEvidence.get(n, {}).get("Rpositions", "-"), p.count(">"), p)
        )
    runs.append((k, len(parent), len(pts), len(terms) - 1, len(oldR)))
    if k.startswith("Ks/") and "Negative637" not in k:
        spans.update(pts)
write("kernel-paths.tsv", "root endpoint binding equivalentR steps path", joins)
write("kernel-reach.tsv", "root constants registrations local reachedViaS", runs)


def expect(s, a):
    p = next(x for x in newNames if x.startswith("Ks/") and x.endswith("|Joint637." + s))
    got = walk([p], arcs)
    assert all(any(v.endswith("|" + u) for v in got) for u in a), (p, a)


expect("Scope.fee_iff", ["Joint637.Need.optimal_iff", "S7.System.residual"])
expect(
    "Scope.executableLeast",
    ["S7.Finite.computes", "S7.Finite.finiteRows", "S7.System.basisLeast"],
)
expect("Events.allWinners", ["S6.File.transport", "Joint637.Events.supports"])
expect(
    "joint_minimum", ["Separate47.separation", "Cuts63.criterion", "Joint637.Screen.transpose"]
)
expect("Events.auditJoint", ["Joint637.receipt", "Joint637.Events.supports"])
expect("Events.smallest", ["S7.System.finiteLeast"])
assert not any(
    k.startswith("Ks/")
    and q.startswith("R/")
    and q.split("|")[0] not in ("R/Bits54", "R/Pool63", "R/Cuts63")
    for k, q, *_ in joins
)


def counts(x):
    return dict(sorted(Counter(x).items()))


summary = dict(
    corrected=[q for q in data if q[4]],
    histModes=counts(q[5] for q in data),
    stages=metrics,
    kernelContexts=len(newNames),
    pathEdges=len(joins),
    namedOldAnchors=len(spans),
    namedOldGroups=counts(rr[anch[n]]["family"] for n in spans),
    linked=[anch[n] for n in sorted(spans)],
)
(z / "summary.json").write_text(
    json.dumps(summary, ensure_ascii=False, indent=1, sort_keys=True) + "\n", encoding="utf-8"
)
print(metrics, summary["histModes"], len(joins), len(spans), summary["namedOldGroups"])
