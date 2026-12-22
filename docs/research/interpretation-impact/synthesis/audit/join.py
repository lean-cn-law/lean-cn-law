"""Link registration positions to concrete elaborated constants by module and origin.
Conservative structural equivalence only: do not infer extensional identity."""

import collections as co
import csv
import gzip
import hashlib
import io
import itertools as it
import json
import os
import time
from pathlib import Path

P = Path(__file__).resolve().parent
os.chdir(P)
b = Path("result")
folder = b / "audit"
folder.mkdir(parents=True, exist_ok=True)


def txt(p):
    return Path(p).read_text(encoding="utf-8-sig")


def table(p):
    return list(csv.DictReader(io.StringIO(txt(p)), delimiter="\t"))


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def save(p, obj):
    (folder / p).write_text(
        json.dumps(obj, ensure_ascii=False, indent=1, sort_keys=True) + "\n", encoding="utf-8"
    )


def emit(fn, h, rows):
    with (folder / fn).open("w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(h.split())
        w.writerows(rows)


def j(p):
    return json.loads(Path(p).read_bytes())


def tip(v):
    return v.split("|", 1)[1]


def owner(v):
    return v.split("|", 1)[0]


def asidlist(items):
    return ",".join(sorted(items)) or "-"


def pairgroup(row, labels):
    return tuple((tip(x), labels[x]) for x in sorted(row, key=lambda x: (tip(x), labels[x])))


def tally(it):
    return dict(sorted(co.Counter(it).items()))


def mat():
    plan = j(b / "plan.json")
    u = j(b / "units.json")
    audit = j(b / "scan.json")
    assert (
        not u["fail"]
        and not audit["bad"]
        and set(plan) == set(u["results"]) == set(audit["modules"])
    )
    assert sha(b / "ast.ndjson.gz") == audit["sha256"]
    data = {}
    repeated = []
    with gzip.open(b / "ast.ndjson.gz", "rt", encoding="utf-8") as f:
        for line in f:
            m, n, k, attr, t, v, usesT, usesB, aux, size = json.loads(line)
            id = m + "|" + n
            row = (
                k,
                json.dumps(attr, ensure_ascii=False),
                t,
                v,
                tuple(usesT),
                tuple(usesB),
                tuple(aux),
            )
            if id in data:
                repeated.append((id, data[id] == row))
                assert data[id] == row, id
            data[id] = row
    missing = co.Counter(
        y for row in data.values() for ys in row[4:] for y in ys if y not in data
    )
    print(
        "all",
        len(data),
        "repeated",
        len(repeated),
        "missing",
        len(missing),
        missing.most_common(5),
        flush=True,
    )
    assert not missing
    return plan, u, data


def match(plan, u, data):
    R = table("refR/evidence/declarations.tsv")
    S = table("refS/complete.tsv")
    refs = co.defaultdict(list)
    names = {}
    origin = co.defaultdict(list)
    occ = co.defaultdict(list)
    hard = {}
    rows = {}
    issues = []
    ax = co.defaultdict(set)
    for m, v in plan.items():
        for p, first, last in v["segments"]:
            refs[p].append((m, first, last))
    for sid in R:
        rid = sid["id"]
        key = sid["file"]
        n = sid["declaration"]
        rows[rid] = dict(
            family=sid["round"],
            name=n,
            field=key,
            line=sid["line"],
            kind="r",
            graph=sid["graph"],
            alias=sid["alias"],
        )
        for m, start, end in refs[key]:
            if sid["module"] != "-" and m != "R/" + sid["module"]:
                continue
            if sid["module"] == "-" and not plan[m].get("early"):
                continue
            lineage = u["results"][m]["axioms"]
            d = n
            if n not in lineage:
                fits = [nm for nm in lineage if nm.endswith("." + n)]
                if len(fits) != 1:
                    issues.append((rid, m, n, "no unique suffix", str(fits[:4])))
                    continue
                d = fits[0]
            h = m + "|" + d
            if h not in data:
                issues.append((rid, m, n, "no record", d))
                continue
            a = start + int(sid["line"]) - 1
            assert a <= end
            ax[rid].add(",".join(lineage[d]) or "none")
            occ[rid].append((h, a))
            origin[h].append(rid)
        if not occ[rid]:
            issues.append((rid, "-", n, "no binding", key))
    for item in S:
        n = item["name"]
        key = item["file"]
        rid = "S:" + n
        assert len(refs[key]) == 1, key
        m, first, end = refs[key][0]
        h = m + "|" + n
        if h not in data:
            issues.append((rid, m, n, "S missing", key))
            continue
        rows[rid] = dict(
            family=item["origins"].split(",")[0].split(".")[0]
            if ".new" in item["origins"] or ".supplement" in item["origins"]
            else "S-prior",
            name=n,
            field=key,
            line=item["line"],
            kind=item["kind"],
            graph="S",
            alias="-",
        )
        assert sha(Path("refS") / key) == item["sha256"], (key, item["sha256"])
        ax[rid].add(item["axioms"])
        occ[rid].append((h, int(item["line"])))
        origin[h].append(rid)
    print(
        "issues",
        len(issues),
        issues[:9],
        "occ",
        len(occ),
        len(origin),
        "multiple",
        [(n, ids) for n, ids in origin.items() if len(ids) > 1][:2],
        flush=True,
    )
    save("binding-errors.json", issues)
    assert not issues and len(occ) == len(R) + len(S)
    for rid, inst in occ.items():
        hard[rid] = min((x[0] for x in inst), key=lambda x: (owner(x), tip(x)))
        names[rid] = tip(hard[rid])
        assert len(ax[rid]) == 1, (rid, ax[rid])
    return R, S, rows, origin, occ, hard, names, ax


def split(data):
    # Each iteration refines the partition, never fusing an already separate class.
    def codes(pairs):
        d = {}
        return {i: d.setdefault(row, len(d)) for i, row in pairs}

    keys = sorted(data)
    coarse = codes((x, data[x][:4]) for x in keys)
    now = coarse
    trend = [len(set(now.values()))]
    while True:
        later = codes((x, (now[x], *(pairgroup(ds, now) for ds in data[x][4:]))) for x in keys)
        trend.append(len(set(later.values())))
        if later == now:
            break
        assert trend[-1] > trend[-2]
        now = later
    sig = codes(
        (
            x,
            (
                data[x][0],
                data[x][1],
                data[x][2],
                pairgroup(data[x][4], now),
                pairgroup(data[x][6], now),
            ),
        )
        for x in keys
    )
    print("partitions", trend, flush=True)
    return now, sig, coarse, trend


def group(keys, projection):
    out = co.defaultdict(list)
    for k in keys:
        out[projection(k)].append(k)
    return {a: sorted(v) for a, v in out.items()}


def sameClass(xs, f):
    return len({f(x) for x in xs}) == 1


def run():
    started = time.time()
    plan, u, data = mat()
    R, S, rows, origin, occ, root, names, ax = match(plan, u, data)
    cls, sig, coarse, trend = split(data)
    variants = {
        rid: sorted({cls[h] for h, _ in inst})
        for rid, inst in occ.items()
        if len({cls[h] for h, _ in inst}) > 1
    }
    save("variants.json", variants)
    print("nonuniform variants", len(variants), list(variants.items())[:3])
    byName = group(rows, lambda rid: names[rid])
    byBody = group(rows, lambda rid: cls[root[rid]])
    byType = group(rows, lambda rid: sig[root[rid]])
    byNaive = group(rows, lambda rid: coarse[root[rid]])

    def mult(block):
        return {k: v for k, v in block.items() if len(v) > 1}

    for col, groups in [("name", byName), ("body", byBody), ("type", byType), ("naive", byNaive)]:
        print(
            col,
            len(groups),
            len(mult(groups)),
            [vs[:3] for vs in list(mult(groups).values())[:2]],
        )
    print("rootkinds", tally((r[0] + " " + data[root[r]][0]) for r in rows), flush=True)
    guard = {rid: tuple(sorted(set(cls[h] for h, _ in inst))) for rid, inst in occ.items()}
    ty = {rid: tuple(sorted(set(sig[h] for h, _ in inst))) for rid, inst in occ.items()}
    eq = group(rows, guard.__getitem__)
    ts = group(rows, ty.__getitem__)

    def listcodes(gs, pfx):
        lab = {}
        n = 0
        for vs in sorted(mult(gs).values()):
            n += 1
            for v in vs:
                lab[v] = pfx + str(n).zfill(3)
        return lab

    eql = listcodes(eq, "P")
    typ = listcodes(ts, "T")

    def detail(a, c):
        q = co.deque([(a, c, [])])
        seen = set()
        while q:
            u0, v0, p = q.popleft()
            if (u0, v0) in seen:
                continue
            seen.add((u0, v0))
            x = data[u0]
            y = data[v0]
            p = p + [tip(u0)]
            if x[:4] != y[:4]:
                return (
                    ">".join(p),
                    u0,
                    v0,
                    ",".join(
                        f for i, f in enumerate(["kind", "shape", "type", "body"]) if x[i] != y[i]
                    ),
                )
            for i in [4, 5, 6]:
                dest = {tip(w): w for w in y[i]}
                for d in x[i]:
                    if tip(d) not in dest:
                        return (">".join(p), u0, v0, "ownership")
                    if cls[d] != cls[dest[tip(d)]]:
                        q.append((d, dest[tip(d)], p))
            if any(set(map(tip, x[i])) != set(map(tip, y[i])) for i in [4, 5, 6]):
                return (">".join(p), u0, v0, "ownership")
        raise ValueError([a, c])

    contrast = []
    for rid in variants:
        source = root[rid]
        for c in variants[rid]:
            if c != cls[source]:
                dest = next(y for y, _ in occ[rid] if cls[y] == c)
                contrast.append(
                    (rid, rid, source, dest, int(sig[source] == sig[dest]), *detail(source, dest))
                )
    for vv in mult(byNaive).values():
        for a, c in it.combinations(vv, 2):
            if guard[a] != guard[c] and cls[root[a]] != cls[root[c]]:
                contrast.append(
                    (
                        a,
                        c,
                        root[a],
                        root[c],
                        int(sig[root[a]] == sig[root[c]]),
                        *detail(root[a], root[c]),
                    )
                )
    emit(
        "contexts.tsv",
        "left right source alternate sameTypeClosure firstDifferingPath nodeL nodeR difference",
        contrast,
    )
    emit(
        "positions.tsv",
        "registration family recorded elaborated origin line kind oldGraph alias axiomList contexts variants typeGroup proofGroup root",
        [
            (
                v,
                row["family"],
                row["name"],
                names[v],
                row["field"],
                row["line"],
                data[root[v]][0],
                row["graph"],
                row["alias"],
                next(iter(ax[v])),
                len(occ[v]),
                len(guard[v]),
                typ.get(v, "-"),
                eql.get(v, "-"),
                root[v],
            )
            for v, row in rows.items()
        ],
    )
    emit(
        "instances.tsv",
        "registration occurrence line typeClass fullClass typeDigest proofDigest",
        [(r, x, i, sig[x], cls[x], data[x][2], data[x][3]) for r in rows for x, i in occ[r]],
    )

    def duplicates():
        for vs in sorted(mult(ts).values()):
            for u0, v0 in it.combinations(vs, 2):
                k = (
                    "structural"
                    if guard[u0] == guard[v0]
                    else "statement-only"
                    if data[root[u0]][0] == "thm"
                    else "port-type-only"
                )
                yield (
                    typ[u0],
                    eql.get(u0, "-"),
                    eql.get(v0, "-"),
                    k,
                    u0,
                    v0,
                    names[u0],
                    names[v0],
                    int(names[u0] == names[v0]),
                    int(u0[0] != v0[0]),
                )

    dup = list(duplicates())
    emit(
        "pairs.tsv",
        "statement proof1 proof2 classification left right name1 name2 sameName cross",
        dup,
    )
    # Each imported copy may match the same statement in a different round. No inference by basename alone.
    anchors = co.defaultdict(list)
    byinst = {}
    for rid, values in occ.items():
        for x, _ in values:
            anchors[tip(x), cls[x]].append(rid)
            assert x not in byinst
            byinst[x] = rid

    def bind(x):
        if x in byinst:
            return byinst[x], "source"
        possible = set(anchors.get((tip(x), cls[x]), ()))
        in_area = sorted(q for q in possible if q[0] == x[0])
        if len(in_area) == 1:
            return in_area[0], "same-name-closure"
        if len(in_area) > 1:
            return None, "ambiguous"
        if len(possible) == 1:
            return next(iter(possible)), "other-universe-copy"
        return (None, "ambiguous") if possible else (None, "absent")

    links = {h: bind(h) for h in data}
    copies = [
        (k, v[0] or "-", v[1], asidlist(set(anchors[tip(k), cls[k]])))
        for k, v in links.items()
        if v[1] not in ("source", "absent") and data[k][0] == "thm"
    ]
    emit("copies.tsv", "instance position method alternatives", sorted(copies))
    # Keep theorem body, statement, and auxiliary references separate. Stop folding at the next recognized position.
    direct = {}
    folded = {}
    signatures = {}
    unresolved = co.Counter()

    def walks(head, edges=(5,), stop=True, signatures=False):
        ans = {}
        seen = {head}
        todo = co.deque([(head, [])])
        while todo:
            u, p = todo.popleft()
            for idx in edges:
                for dest in data[u][idx]:
                    if dest in seen:
                        continue
                    seen.add(dest)
                    path = p + [dest]
                    rid, method = links[dest]
                    if rid is not None:
                        ans[rid] = (len(path), method, ">".join(path))
                        if stop:
                            continue
                    elif method == "ambiguous" and not signatures:
                        unresolved[dest] += 1
                    todo.append((dest, path))
        return ans

    for rid, entries in occ.items():
        for head, _ in entries:
            hits = walks(head)
            folded[head] = hits
            direct[head] = {k: v for k, v in hits.items() if v[0] == 1}
            signatures[head] = walks(head, (4,), signatures=True)

    def indexEdges(mapping):
        acc = {}
        for rid, entries in occ.items():
            for head, _ in entries:
                for tar, out in mapping[head].items():
                    if tar == rid:
                        continue
                    if (rid, tar) not in acc:
                        acc[rid, tar] = []
                    acc[rid, tar].append((head, *out))
        return acc

    AF = indexEdges(folded)
    AT = indexEdges(signatures)
    AD = indexEdges(direct)

    def export(acc):
        for (r1, r2), vs in sorted(acc.items()):
            h0, depth, method, p0 = min(vs, key=lambda x: (x[1], x[0]))
            yield r1, r2, depth, len(vs), len(occ[r1]), method, h0, p0

    for out, bank in [("value", AF), ("type", AT)]:
        emit(
            out + "-edges.tsv", "from to depth contexts total mapping witness path", export(bank)
        )
    hist = {
        (a["id"], d.lstrip("~")): ("folded" if d[0] == "~" else "direct")
        for a in R
        if a["dependencies"] != "-"
        for d in a["dependencies"].split(",")
    }
    assert len(hist) == 2932
    allproofs = {}
    allrefs = {}

    def locate(a, d):
        for kind, actual in [("direct", AD), ("folded", AF), ("type", AT)]:
            if (a, d) in actual:
                rec = actual[a, d]
                h0, _, how, path = min(rec, key=lambda x: (x[1], x[0]))
                return kind, how, len(rec), len(occ[a]), h0, path
        for k, edges, cache in [("transitive", (5,), allproofs), ("mixed", (4, 5, 6), allrefs)]:
            rs = []
            for h, _ in occ[a]:
                if h not in cache:
                    cache[h] = walks(h, edges, False, True)
                if d in cache[h]:
                    rs.append((h, *cache[h][d]))
            if rs:
                h0, _, how, path = min(rs, key=lambda x: (x[1], x[0]))
                return k, how, len(rs), len(occ[a]), h0, path
        return "not-recovered", "-", 0, len(occ[a]), "-", "-"

    old = [(a, d, k, *locate(a, d)) for (a, d), k in sorted(hist.items())]
    emit("historical.tsv", "from to then now mapping contexts total witness path", old)
    # Old S7 actual paths, check the exact sequence and module, not only the endpoint.
    checks = []
    for row in S:
        if row["S7_value_path"] == "loaded":
            continue
        path = row["S7_value_path"].split(" -> ")
        h = root["S:" + path[0]]
        pos = [h]
        for expected in path[1:]:
            found = [d for d in data[h][5] if tip(d) == expected]
            if len(found) != 1:
                break
            h = found[0]
            pos.append(h)
        ok = len(path) == len(pos) and h == root["S:" + row["name"]]
        checks.append((row["name"], int(ok), ">".join(pos), ">".join(path)))
    emit("S7-paths.tsv", "target allSteps rawPath previousPath", checks)

    # Reachability of R proof copies in S, including helper constants omitted from the S registry.
    def viaAll():
        step = {}
        todo = co.deque()
        for rid in rows:
            if rows[rid]["family"] == "S7":
                step[root[rid]] = []
                todo.append(root[rid])
        while todo:
            v = todo.popleft()
            for t in data[v][5]:
                if t not in step:
                    step[t] = step[v] + [v]
                    todo.append(t)
        return step

    track = viaAll()
    rindex = co.defaultdict(set)
    for rid, values in occ.items():
        if rid.startswith("R"):
            for x, _ in values:
                rindex[tip(x), cls[x]].add(rid)
    archiveS = []
    for h in sorted(data):
        if not h.startswith("S/") or data[h][0] != "thm":
            continue
        archived = rindex[tip(h), cls[h]]
        if archived:
            archiveS.append(
                (
                    h,
                    byinst.get(h, "-"),
                    asidlist(archived),
                    int(h in track),
                    ">".join(track[h] + [h]) if h in track else "-",
                )
            )
    emit("R-in-S.tsv", "Scontext Sregistration Rpositions reachedByS7 witness", archiveS)
    # Count graph changes under exact criteria and export a complete round-by-round ledger.
    families = group(rows, lambda rid: rows[rid]["family"])

    def rowsOf(area):
        return {rid for rid in rows if rid.startswith(area)}

    def groupstats(keys):
        ids = set(keys)
        theo = {i for i in ids if data[root[i]][0] == "thm"}

        def degree(x):
            hits = {(a, v) for a, v in x if a in ids}
            # Count each source once, even when it points to several targets.
            senders = {a for a, _ in hits}
            return dict(
                edges=len(hits),
                senders=len(senders),
                incoming=len(set(d for a, d in x if d in ids)),
                absent=sum(rows[a]["graph"] == "no" for a in senders),
            )

        return dict(
            size=len(ids),
            thm=len(theo),
            instances=sum(len(occ[i]) for i in ids),
            nonuniform=len(ids & variants.keys()),
            empty=len([i for i in ids if not data[root[i]][5]]),
            names=len({names[i] for i in ids}),
            identities=len({guard[i] for i in ids}),
            theoremForms=len({guard[i] for i in theo}),
            statements=len({ty[i] for i in theo}),
            literalGroups=len({coarse[root[i]] for i in theo}),
            aliases=sum(rows[i]["alias"] != "-" for i in ids),
            oldIndexed=sum(rows[i]["graph"] == "yes" for i in ids),
            direct=degree(AD),
            foldedInclusive=degree(AF),
            type=degree(AT),
        )

    families2 = {k: groupstats(v) for k, v in families.items()}
    emit(
        "stages.tsv",
        "stage positions thm forms statements aliases oldIndexed instances contextsVaried valueDirect valueToNext signature",
        [
            (
                k,
                v["size"],
                v["thm"],
                v["theoremForms"],
                v["statements"],
                v["aliases"],
                v["oldIndexed"],
                v["instances"],
                v["nonuniform"],
                v["direct"]["edges"],
                v["foldedInclusive"]["edges"],
                v["type"]["edges"],
            )
            for k, v in sorted(families2.items())
        ],
    )
    no = {rid for rid in rows if rows[rid]["graph"] == "no"}
    oldrs = {a for p in hist for a in p}
    summary = dict(
        totals=groupstats(rows),
        public=groupstats(rowsOf("R")),
        case=groupstats(rowsOf("S")),
        newS=groupstats(
            [k for k in rows if k.startswith("S") and rows[k]["family"] != "S-prior"]
        ),
        views=trend,
        constants=len(data),
        kinds=tally(k[0] + "." + v[0] for k, v in data.items()),
        differences=tally(a[-1] for a in contrast),
        groups=dict(
            body=len(mult(eq)),
            type=len(mult(ts)),
            name=len(mult(byName)),
            naive=len(mult(byNaive)),
        ),
        pairs=tally(v[3] + "." + str(v[-1]) for v in dup),
        s7verified=tally(str(x[1]) for x in checks),
        inS=len(archiveS),
        reachedS7=sum(x[3] for x in archiveS),
        listedInS=sum(x[1] != "-" for x in archiveS),
        old=tally(".".join(v[2:4]) for v in old),
        oldEndpointCount=len(oldrs),
        edgeMap=tally(u[5] for u in export(AF)),
        oldOutside=dict(
            total=len(no),
            withIndexEdge=len(no & {d for pair in AF for d in pair}),
            rawBodyRef=sum(any(data[h][5] for h, _ in occ[k]) for k in no),
            newIncident=len([p for p in AF if set(p) & no]),
        ),
        ambiguous=tally(x[2] for x in copies),
        unresolvedFoldNames=len(unresolved),
        stages=families2,
    )
    save("summary.json", summary)
    emit("ambiguous.tsv", "copy paths", sorted(unresolved.items()))
    print(
        json.dumps(
            {k: v for k, v in summary.items() if k not in ("stages", "case", "newS", "kinds")},
            ensure_ascii=False,
        )
    )
    print("links", len(AF), len(AT), "time", round(time.time() - started, 2), flush=True)


if __name__ == "__main__":
    run()
