"""Reconstruct the controlled panels. Never infer legal facts from test outcomes."""

import csv
import json
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path

P = Path(__file__).resolve().parent
DATA = P / "data"
OUT = P / "result/menus"


def load(path):
    return json.loads(Path(path).read_bytes())


def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        json.dumps(data, sort_keys=True, indent=1, ensure_ascii=False) + "\n", encoding="utf-8"
    )


def tab(name):
    with (DATA / (name + ".tsv")).open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def stream(stage):
    return [json.loads(row) for row in (DATA / f"{stage}.jsonl").read_bytes().splitlines()]


def combos(xs, k=None):
    """Subsets in reproducible order, including empty when k is nonnegative."""

    def order(item):
        if isinstance(item, str):
            # Preserve the frozen S7 row order; break ties for anagrams.
            return sorted(item), item
        return sorted(item) if isinstance(item, (set, frozenset)) else item

    ordered = sorted(xs, key=order)
    for size in range((len(xs) if k is None else min(len(xs), k)) + 1):
        for t in combinations(ordered, size):
            yield frozenset(t)


def rows(family):
    return sorted(sorted(row) for row in family)


def mat(family):
    return frozenset(map(frozenset, family))


def hits(chosen, bank):
    return all(chosen & q for q in bank)


def cut(old, new):
    return frozenset(
        q for q in new if not any(r < q for r in new) and not any(r <= q for r in old)
    )


def show(x):
    return json.dumps(x, ensure_ascii=True, separators=(",", ":"))


def check_early():
    groups = [set(row["listed"].split(",")) for row in tab("s1")]
    universe = set.union(*groups)
    assert list(map(len, groups)) == [4, 3, 4] and set.intersection(*groups) == {"惠普"}
    # Fill missing membership entries only within this table.
    missing = {(b, i) for i, g in enumerate(groups) for b in universe - g}
    optimum = next(
        update
        for update in combos(missing)
        if sum(all(b in g or (b, i) in update for i, g in enumerate(groups)) for b in universe)
        >= 3
    )
    assert len(optimum) == 2
    src = {r["key"]: r for r in tab("s2-sources")}
    obs = {r["id"]: r for r in tab("s2")}
    domain = {r["id"]: r for r in tab("s2-domain")}
    assert len(src) == 9 and len({r["project"] for r in src.values()}) == 8
    assert len(obs) == 34 and {i.split(".")[0] for i in obs} == src.keys()
    assert len(domain) == 11 and all(
        src[k.split(".")[0]]["version"] == v["version"] for k, v in domain.items()
    )
    # Policy input: archive status comes from the source record. No signature transfer.
    conditional = domain.keys() - {"JY35.original"}
    assert conditional < obs.keys()
    pairs = Counter()
    for x, y in product(obs, repeat=2):
        pairs["read" if x == y and x in conditional else "blocked"] += 1
    assert pairs == {"read": 10, "blocked": 1146}
    assert (
        len(
            {
                (x, y)
                for x, y in product(conditional, repeat=2)
                if x != y and x.split(".")[0] != y.split(".")[0]
            }
        )
        == 68
    )
    fields = tab("s3")
    refs = {r["ref"] for r in tab("references")}
    decisions = Counter()
    errors = Counter()
    for f in fields:
        assert set(f["ref"].split(",")) <= refs
        a, b = f["prior"], f["current"]
        result = (
            "revisit"
            if f["admit"] == "0"
            else "pending"
            if "?" in (a, b)
            else "keep"
            if a == b
            else "revisit"
        )
        assert result == f["expected"], f
        decisions[result] += 1
        if a == b and result != "keep":
            errors[result] += 1
    assert len({(f["case"], f["from"], f["to"]) for f in fields}) == 10
    assert decisions == {"keep": 17, "pending": 16, "revisit": 20} and errors == {
        "revisit": 3,
        "pending": 12,
    }
    return dict(S1_min_entries=len(optimum), S2=pairs, S3=decisions, S3_false_reuse=errors)


def fee_plans(offers):
    choices = list(offers)
    best = min((fee for fee, _ in choices), default=None)
    return best, [plan for fee, plan in choices if fee == best]


def questionnaires():
    """Compare fixed hitting sets with a minimax adaptive tree over the same columns."""
    frozen = tab("s4-expected")
    outcomes = []
    for panel, expect in zip(stream("s4"), frozen, strict=True):
        worlds = panel["worlds"]
        costs = panel["costs"]
        assert panel["id"] == expect["id"] and len(worlds) == int(expect["rows"])
        assert all(len(w["read"]) == len(costs) for w in worlds)
        assert all(type(c) is int and c >= 0 for c in costs)
        columns = frozenset(range(len(costs)))
        targets = [frozenset(w["answer"]) for w in worlds]
        conflicts = [
            frozenset(i for i in columns if u["read"][i] != v["read"][i])
            for u, v in combinations(worlds, 2)
            if set(u["answer"]) != set(v["answer"])
        ]
        fixed, ties = fee_plans(
            (sum(costs[i] for i in plan), plan)
            for plan in combos(columns)
            if worlds and hits(plan, conflicts)
        )

        @cache
        def tree(active):
            if not active:
                return None
            if len({targets[n] for n in active}) == 1:
                return 0
            offers = []
            for column in columns:
                parts = {}
                for n in active:
                    parts.setdefault(worlds[n]["read"][column], []).append(n)
                # Constant tests cannot improve a nonnegative optimum.
                if len(parts) < 2:
                    continue
                children = [tree(tuple(part)) for part in parts.values()]
                if None not in children:
                    offers.append(costs[column] + max(children))
            return min(offers, default=None)

        adaptive = tree(tuple(range(len(worlds))))
        state = "empty" if not worlds else "impossible" if fixed is None else "ok"

        def entry(n):
            return "-" if n is None else str(n)

        assert (state, entry(fixed), entry(adaptive)) == (
            expect["status"],
            expect["fixed"],
            expect["adaptive"],
        ), panel["id"]
        outcomes.append(
            dict(id=panel["id"], state=state, fixed=fixed, adaptive=adaptive, plans=rows(ties))
        )
    assert Counter(o["state"] for o in outcomes) == dict(empty=1, ok=18, impossible=3)
    assert sum(o["adaptive"] < o["fixed"] for o in outcomes if o["state"] == "ok") == 5
    save(OUT / "questions.json", outcomes)
    return len(outcomes)


def universe(p):
    items = frozenset(c["id"] for c in p["claims"])
    assert len(items) == len(p["claims"]) and len(set(p["rows"])) == len(p["rows"])
    assert set(p["trigger"] + p["bad"]) <= set(p["rows"])
    assert all(
        type(c["cost"]) is int and c["cost"] >= 0 and set(c["allow"]) <= set(p["rows"])
        for c in p["claims"]
    )
    return items


def price(p, plan):
    return sum(c["cost"] for c in p["claims"] if c["id"] in plan)


def opposition(p, w):
    return frozenset(c["id"] for c in p["claims"] if w not in c["allow"])


def live(p, plan, losses):
    """One common loss must defeat all objectors to the same row."""
    return frozenset(w for w in p["rows"] if any(opposition(p, w) & plan <= t for t in losses))


def effect(p, u):
    return frozenset(e["id"] for e in p["claims"] if u.intersection(e["deps"]))


def status(p, kept):
    if not p["rows"]:
        return "empty"
    if not kept:
        return "conflict"
    bad = kept.intersection(p["bad"])
    return "holds" if not bad else "fails" if bad == kept else "mixed"


def tariffs(p, losses):
    full = live(p, universe(p), losses)
    # With all claims as the baseline, a subset can only expand the live set.
    prices = [(price(p, x), live(p, x, losses)) for x in combos(universe(p))]
    support = min(
        (cost for cost, ys in prices if full and not ys.intersection(p["bad"])), default="-"
    )
    exact = min((cost for cost, ys in prices if full and ys == full), default="-")
    return full, str(support), str(exact)


def constraints():
    summary = Counter()
    for p, r, m in zip(stream("s5"), tab("s5-expected"), tab("s5-map"), strict=True):
        assert p["id"] == r["id"] == m["id"]
        roots = {k for c in p["claims"] for k in c["deps"]}
        losses = {effect(p, u) for u in combos(roots, p["k"])}
        ys, support, exact = tariffs(p, losses)
        assert (status(p, ys), support, exact) == (
            r["state"],
            r["min_support"],
            r["min_exact"],
        ), p["id"]
        for col, part in (
            ("keep", ys),
            ("active", ys.intersection(p["trigger"])),
            ("bad", ys.intersection(p["bad"])),
        ):
            assert (",".join(sorted(part)) or "-") == r[col], (r["id"], col)
        summary[r["state"]] += 1
    assert summary == dict(holds=21, mixed=14, fails=3, conflict=1, empty=1)
    return summary


def valid_parts(p):
    # Restricted-growth string enumeration, independent of the cluster procedure.
    names = p["roots"]

    def back(prefix):
        if len(prefix) == len(names):
            d = dict(zip(names, prefix))
            if any(d[i] != d[j] for i, j in p["same"]) or any(
                d[i] == d[j] for i, j in p["different"]
            ):
                return
            yield [frozenset(a for a in names if d[a] == k) for k in sorted(set(prefix))]
        else:
            for a in range(2 + max(prefix, default=-1)):
                yield from back(prefix + [a])

    return list(back([]))


def masks(p):
    # Close 'same' by merging blocks. A cluster is a union of blocks with no 'apart' pair.
    block = {k: k for k in p["roots"]}
    for x, y in p["same"]:
        u, v = block[x], block[y]
        block = {k: u if w == v else w for k, w in block.items()}
    if any(block[x] == block[y] for x, y in p["different"]):
        return None
    return [
        frozenset(u for u, b in block.items() if b in ys)
        for ys in combos(sorted(set(block.values())))
        if not any(block[x] in ys and block[y] in ys for x, y in p["different"])
    ]


def front(values):
    return {q for q in values if q and not any(q < t for t in values)}


def partitions():
    counts = Counter()
    for p, r in zip(stream("s6"), tab("s6-expected"), strict=True):
        assert (r["id"], r["group"]) == (p["id"], p["group"])
        parts = valid_parts(p)
        groups = masks(p)
        assert len(parts) == int(r["partitions"]) and bool(parts) == (groups is not None)
        assert all(set(c["deps"]) <= set(p["roots"]) for c in p["claims"])
        if not parts:
            assert r["status"] == "invalid_lineage"
            counts["inconsistent"] += 1
            continue
        assert r["status"] != "invalid_lineage"
        possible = {effect(p, b) for part in parts for b in part} | {frozenset()}
        assert possible == {effect(p, g) for g in groups}
        top = front(possible)

        def losses(profiles):
            return {frozenset().union(*batch) for batch in combos(profiles, p["k"])}

        original = {
            frozenset().union(*(effect(p, g) for g in batch))
            for part in parts
            for batch in combos(part, p["k"])
        }
        reduced = losses(top)
        assert front(original) == front(reduced)
        kept, support, exact = tariffs(p, original)
        assert (kept, support, exact) == tariffs(p, reduced)
        assert (status(p, kept), support, exact) == (r["status"], r["support"], r["exact"]), p[
            "id"
        ]
        names = set().union(*top)
        separate = losses({frozenset({x}) for x in names})
        pooled = losses({frozenset(names)})
        result = Counter(
            masks=len(possible) - 1, front=len(top), extraRawEffects=len(original - reduced)
        )
        for selection in combos(universe(p)):
            expected = live(p, selection, original)
            assert expected == live(p, selection, reduced)
            result["unsafeSplit"] += expected != live(p, selection, separate)
            result["unsafeMerge"] += expected != live(p, selection, pooled)
            result["menus"] += 1
            result["checks"] += len(p["rows"])
        for key, val in result.items():
            assert int(r[key]) == val, (p["id"], key, val)
        counts.update(result)
        counts["strict"] += bool(original - reduced)
    assert [
        counts[k] for k in ("inconsistent", "masks", "front", "menus", "checks", "strict")
    ] == [5, 324, 129, 903, 7020, 36]
    return counts


def event(e):
    """Fixed-point reachability per node, evaluated without a cache across events."""
    catalog = {n["id"]: n for n in e["nodes"]}
    causes = frozenset(e["causes"])
    assert len(catalog) == len(e["nodes"]) and len(causes) == len(e["causes"])
    closures = {}
    for name in catalog:
        reach = {name}
        while True:
            bigger = reach.union(*(catalog[u]["parents"] for u in reach))
            if reach == bigger:
                break
            reach = bigger
        known = frozenset().union(*(catalog[u]["local"] for u in reach))
        assert known <= causes
        closed = all(catalog[u]["closed"] for u in reach)
        closures[name] = (known, known if closed else causes)
    losses = [
        {
            frozenset(c["id"] for c in e["claims"] if failures & closures[c["node"]][i])
            for failures in combos(causes, e["k"])
        }
        for i in [0, 1]
    ]
    names = universe(e)
    lo, hi = (live(e, names, loss) for loss in losses)
    bad_lo = lo.intersection(e["bad"])
    bad_hi = hi.intersection(e["bad"])
    assert lo <= hi
    B = frozenset(opposition(e, w) - loss for w in e["bad"] for loss in losses[1])
    release = bool(lo) and not bad_hi
    cost, winners = fee_plans((price(e, x), x) for x in combos(names) if release and hits(x, B))
    assert bool(winners) == release
    for x in combos(names):
        assert hits(x, B) == (not live(e, x, losses[1]).intersection(e["bad"]))
    if not e["rows"]:
        state = "empty_domain"
    elif not hi:
        state = "conflict"
    elif not lo:
        state = "unverified_nonempty"
    elif not bad_hi:
        state = "admissible"
    elif not bad_lo:
        state = "open_risk"
    elif hi == bad_hi:
        state = "only_bad"
    else:
        state = "mixed"
    triggered = hi.intersection(e["trigger"])
    trigger_state = (
        "unwitnessed"
        if not lo
        else "all"
        if triggered == hi
        else "none"
        if not triggered
        else "undetermined"
    )
    record = dict(
        group=e["group"],
        event=e["id"],
        previous=e["prev"],
        question=e["question"],
        lower=sorted(lo),
        upper=sorted(hi),
        lower_bad=sorted(bad_lo),
        upper_bad=sorted(bad_hi),
        lower_trigger=sorted(lo.intersection(e["trigger"])),
        upper_trigger=sorted(triggered),
        status=state,
        test_ok=release,
        trigger_status=trigger_state,
        cost=cost,
        all_minima=rows(winners) if release else None,
    )
    return (names, B, record)


def transition(old, new, lean):
    previous, A, p = old
    U, B, q = new
    same = p["question"] == q["question"]
    projected = frozenset(t & U for t in A)
    Z = cut(projected, B)
    menus = {s for s in combos(U) if hits(s, A)}
    assert menus == {s for s in combos(U) if hits(s, projected)}
    assert Z <= cut(A, B)
    if menus:
        assert all(hits(s, Z) == hits(s, B) for s in menus)
        # Reject every cheaper row subfamily, and every different one of equal size.
        for plan in combos(B, len(Z)):
            if plan != Z:
                assert any(hits(s, plan) and not hits(s, B) for s in menus)
    else:
        assert not Z
    witnesses = []
    for t in sorted(Z, key=sorted):
        witness = U - t
        assert witness in menus and not hits(witness, B) and hits(witness, B - {t})
        witnesses.append(dict(row=sorted(t), old_pass=sorted(witness)))
    winners = mat(p["all_minima"] or [])
    left = {s for s in winners if s <= U}
    assert left <= menus
    counts = Counter()
    if same:
        counts["oldWinningPlans"] = len(winners)
        counts["idKept"] = len(left)
        counts["surviving"] = sum(bool(q["lower"]) and hits(s, B) for s in left)
        counts["optimal"] = len(left & mat(q["all_minima"] or []))
        if menus:
            counts.update(eligible=1, full=len(cut(A, B)), projected=len(Z))
        else:
            counts["empty"] = 1
    else:
        counts["different"] = 1
    detail = dict(
        group=p["group"],
        source=p["event"],
        target=q["event"],
        ids=sorted(U),
        retired=sorted(previous - U),
        old=rows(A),
        new=rows(B),
        projected=rows(projected),
        base=rows(cut(A, B)),
        eligible=len(menus),
        sameLabel=same,
        positiveNewAnchor=bool(q["lower"]),
        scopeMin=rows(Z) if menus else None,
        witness=witnesses,
    )
    clause = (
        "(S7.Finite.reduce (Joint637.Scope.restrictNames "
        + show(rows(A))
        + " "
        + show(sorted(U))
        + ") "
        + show(rows(B))
        + ")"
    )
    lean.append("#guard " + clause + " == " + show(rows(Z)))
    lean.append(
        "#guard (S7.Finite.within "
        + show(sorted(U))
        + " "
        + show(sorted(U))
        + ") && "
        + show(rows(B))
        + ".all (fun (t : S7.Finite.Row) => S7.Finite.within t "
        + show(sorted(U))
        + ")"
    )
    # Validate actual old-success truth values on all current subsets as well.
    lean.append(
        "#guard (["
        + ",".join(show(sorted(s)) for s in combos(U))
        + "] : S7.Finite.Bank).all (fun t => !(S7.Finite.check "
        + show(rows(A))
        + " t) || (S7.Finite.check "
        + clause
        + " t == S7.Finite.check "
        + show(rows(B))
        + " t))"
    )
    return detail, counts


def transitions():
    built = {}
    details = []
    lean = ["import Scope637", ""]
    counts = Counter()
    for e, r in zip(stream("s7"), tab("s7-expected"), strict=True):
        key = (e["group"], e["id"])
        assert key not in built
        built[key] = event(e)
        y = built[key][2]
        assert y.keys() == r.keys()
        for field, v in y.items():
            expected = r[field] if isinstance(v, str) else json.loads(r[field])
            if field == "all_minima" and expected is not None:
                expected = rows(expected)
            assert show(v) == show(expected), (key, field, v, expected)
        if e["prev"] is not None:
            detail, record = transition(built[e["group"], e["prev"]], built[key], lean)
            details.append(detail)
            counts.update(record)
    assert len(built) == 80 and len(details) == 66 and len(lean) - 2 == 198
    assert counts == dict(
        eligible=32,
        empty=31,
        different=3,
        full=16,
        projected=14,
        oldWinningPlans=41,
        idKept=35,
        surviving=17,
        optimal=11,
    )
    assert [
        r["target"]
        for r in details
        if r["sameLabel"] and r["eligible"] and len(r["base"]) > len(r["scopeMin"])
    ] == ["A06", "D05"]
    assert [built["common", k][2]["trigger_status"] for k in ("B08", "B09")] == ["all", "none"]
    assert all(not built["common", k][2]["test_ok"] for k in ("B08", "B09"))
    save(OUT / "runs.json", details)
    save(OUT / "counts.json", dict(guards=len(lean) - 2, counts=counts))
    (OUT / "Cases637.lean").write_bytes(("\n".join(lean) + "\n").encode())
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    stats = check_early()
    stats.update(S4=questionnaires(), S5=constraints(), S6=partitions(), S7=transitions())
    save(OUT / "series.json", stats)
    print(json.dumps(stats, sort_keys=True))
