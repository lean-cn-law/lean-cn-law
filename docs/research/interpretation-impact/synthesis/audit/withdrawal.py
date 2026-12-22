"""Replay A05→A06 on the published S7 inputs. No engineering code is imported."""

import csv
import hashlib
import itertools
import json
import re
import statistics
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")

SRC = Path("a06")
OUT = Path("result/a06")
PHASES = ("missing", "issued", "withdrawn", "stale_after_withdrawal")
MODULES = ("TemporalA06", "InputA06", "CaseA06", "TraceA06", "ReportA06")


def subsets(items):
    for k in range(len(items) + 1):
        for part in itertools.combinations(sorted(items), k):
            yield frozenset(part)


def join(items):
    return ",".join(sorted(items))


def flag(value):
    return "true" if value else "false"


def write_table(name, rows):
    with (OUT / name).open("w", encoding="utf-8", newline="") as stream:
        csv.writer(stream, delimiter="\t", lineterminator="\n").writerows(rows)


def save(name, value):
    (OUT / name).write_text(json.dumps(value, sort_keys=True, indent=2) + "\n", encoding="utf-8")


def events():
    data = [json.loads(s) for s in Path("data/s7.jsonl").read_bytes().splitlines()]
    old, new = [e for e in data if e["id"] in {"A05", "A06"}]
    assert old["id"] == new["prev"] == "A05" and new["id"] == "A06"
    assert new["claims"] == [c for c in old["claims"] if c["id"] != "n"]
    for e in (old, new):
        assert set(e) == set("id prev question group k rows bad trigger causes nodes claims".split())
        assert e["group"] == "common" and e["question"] == "formed" and e["k"] == 1
        assert e["rows"] == ["0", "1"] and e["bad"] == ["1"] and e["trigger"] == ["0"]
        assert e["causes"] == ["h", "i"] and e["nodes"] == old["nodes"]
        for field in ("claims", "nodes"):
            assert len({x["id"] for x in e[field]}) == len(e[field])
        for node in e["nodes"]:
            assert node["closed"] is True and not node["parents"]
            assert set(node["local"]) <= set(e["causes"])
        for c in e["claims"]:
            assert c["node"] in {x["id"] for x in e["nodes"]}
            assert set(c["allow"]) <= set(e["rows"]) and type(c["cost"]) is int and c["cost"] >= 0
    return old, new


def lean_event(e):
    def literal(x):
        if isinstance(x, list):
            return "[" + ", ".join(map(literal, x)) + "]"
        if isinstance(x, str):
            assert re.fullmatch("[a-zA-Z0-9]+", x)
        else:
            assert type(x) in (int, bool) and x >= 0
        return json.dumps(x)

    def packed(field, keys):
        fields = keys.split()
        assert all(set(item) == set(fields) for item in e[field])
        rows = ["⟨" + ", ".join(literal(item[k]) for k in fields) + "⟩" for item in e[field]]
        return "[\n    " + ",\n    ".join(rows) + "]"

    fields = [literal(e[k]) for k in "id prev group question k rows bad trigger causes".split()]
    fields += [packed("nodes", "id local parents closed"), packed("claims", "id node allow cost")]
    return (
        "def " + e["id"].lower() + " : Event :=\n  ⟨" + ", ".join(fields[:5])
        + ",\n   " + ", ".join(fields[5:8]) + ",\n   " + ",\n   ".join(fields[8:]) + "⟩\n\n"
    )


def evaluate(e, candidate):
    """Intersect the surviving records under ONE fault, then take the union of images."""
    sources = {node["id"]: set(node["local"]) for node in e["nodes"]}
    papers = [c for c in e["claims"] if c["id"] in candidate]
    joint = []
    for fault in (set(), {"h"}, {"i"}):
        live = set(e["rows"])
        for paper in papers:
            if not (fault & sources[paper["node"]]):
                live.intersection_update(paper["allow"])
        joint.extend((row, join(fault)) for row in sorted(live))
    failed = [(row, fault) for row, fault in joint if row in e["bad"]]
    return failed, {row for row, _ in joint}, sum(c["cost"] for c in papers)


def replay():
    OUT.mkdir(parents=True, exist_ok=True)
    old, new = events()
    with Path("data/s7-expected.tsv").open(encoding="utf-8", newline="") as stream:
        refs = [r for r in csv.DictReader(stream, delimiter="\t") if r["event"] in {"A05", "A06"}]
    menu, tight = ({c["id"] for c in e["claims"]} for e in (old, new))
    assert len(menu) == 5 and menu - tight == {"n"} and tight < menu
    cells = [("event", "candidate", "local_names", "covers_bad", "image", "cost_if_local")]
    trace = []
    passes = []
    winners = []
    for event, roster, ref in zip((old, new), (menu, tight), refs, strict=True):
        assert ref["event"] == event["id"] and ref["test_ok"] == "true"
        fees = {}
        for p in subsets(menu):
            failed, image, price = evaluate(event, p)
            fields = [event["id"], join(p), flag(p <= roster), flag(not failed), join(image)]
            trace.append("|".join(["CELL", *fields, str(price)]))
            cells.append([*fields, price if p <= roster else "-"])
            if p <= roster and not failed:
                fees[p] = price
        best = min(fees.values())
        chosen = {p for p, price in fees.items() if price == best}
        assert best == int(ref["cost"]) == 3
        assert chosen == set(map(frozenset, json.loads(ref["all_minima"])))
        passes.append(set(fees))
        winners.append(chosen)
    assert len(passes[0]) == 12 and len(passes[1]) == 4
    assert winners[0] == winners[1] and len(winners[0]) == 2

    steps = [("phase", "candidate", "membership", "old_optimal", "passes_row_test",
              "missed_row/fault", "new_image", "known_price")]
    summary = {}
    for k, phase in enumerate(PHASES):
        active = phase == "issued"
        upper = tight if active else menu
        failures = {}
        for p in sorted(passes[0], key=lambda part: (len(part), sorted(part))):
            scoped, known = p <= upper, p <= tight
            failed, image, price = evaluate(new, p)
            assert "0" in image and bool(failed) == ("transcript" not in p)
            missing = ",".join(row + "/" + fault for row, fault in failed)
            if scoped:
                failures[p] = failed
            shown = missing if scoped else "-"
            answer = join(image)
            trace.append("|".join(["STEP", str(k), join(p), flag(active), flag(scoped), flag(known),
                                   str(int(not active)), missing, shown, answer,
                                   answer if scoped else "-", flag(not failed)]))
            status = "outside" if not scoped else ("in_scope" if known else "membership_pending")
            steps.append([phase, join(p), status, flag(p in winners[0]),
                          flag(not failed) if scoped else "-", shown, answer if scoped else "-",
                          price if known else "-"])
        # Try every uniform subfamily of the three target rows, including the empty one.
        sufficient = [
            trial for trial in subsets(["", "h", "i"])
            if all(all(fault in trial for _, fault in miss) for miss in failures.values())
        ]
        minimum = min(map(len, sufficient))
        least = [p for p in sufficient if len(p) == minimum]
        assert least == [frozenset() if active else frozenset({"i"})]
        lost = sum(bool(miss) for miss in failures.values())
        assert (len(failures), lost) == ((4, 0) if active else (12, 4))
        if not active:
            assert failures[frozenset({"n", "original"})] == [("1", "i")]
        summary[phase] = dict(eligible=len(failures), failed=lost, probes=minimum,
                              sufficient_subfamilies=len(sufficient))
    assert len(set(trace)) == len(trace) == 112
    write_table("snapshots.tsv", cells)
    write_table("steps.tsv", steps)
    save("phases.json", summary)
    (OUT / "expected.txt").write_text("\n".join(sorted(trace)) + "\n", encoding="utf-8")
    print("A05→A06: 64 cells, 48 stage-candidates, uniform minimum 1/0/1/1.")


def check_pairs():
    """Summarize prior paired differences, without treating this replay as a fresh timing run."""
    with (SRC / "paired.tsv").open(encoding="utf-8", newline="") as stream:
        pairs = list(csv.DictReader(stream, delimiter="\t"))
    assert [int(r["pair"]) for r in pairs] == list(range(1, 33))
    report = {}
    for key in pairs[0]:
        if key == "pair":
            continue
        values = [int(r[key]) for r in pairs]
        report[key] = [statistics.median(values), sum(v > 0 for v in values)]
    assert report == {
        "check_ns": [1750, 26], "indexed_ns": [-8500, 3], "main_ns": [-1001050, 15],
        "ordinary_main_ns": [-234900, 16], "session_ns": [-493400, 14],
        "hot4_batch_ns": [228700, 27], "marginal_ns": [-1592250, 0],
    }
    save("paired.json", report)


def verify_lean(directory, run, tool):
    """Reuse the independently rebuilt S objects and the audited Guard637 object."""
    modules, names, edges = {}, {}, {}
    for module in MODULES:
        if module == "InputA06":
            source = (SRC / "InputA06.in").read_text(encoding="utf-8")
            source += "\n" + "".join(map(lean_event, events())) + "end A06\n"
        else:
            source = (SRC / (module + ".lean")).read_text(encoding="utf-8")
        assert not re.search(r"\b(unsafe|partial|sorry|admit|native_decide|maxRecDepth|axiom)\b", source)
        assert re.findall("^namespace (.*)", source, re.M) == ["A06"]
        file = directory / (module + ".lean")
        file.write_text(source, encoding="utf-8")
        modules[module] = hashlib.sha256(file.read_bytes()).hexdigest()
        assert not run(["lean", "-j1", "-o", module + ".olean", file.name]).strip()
        declared = {
            "A06." + match[1]: i
            for i, line in enumerate(source.splitlines(), 1)
            if (match := re.match(r"^theorem\s+(\w+)", line))
        }
        seen = set()
        for row in run([str(tool), module]).splitlines():
            owner, name, kind, attrs, _, _, _, refs, _ = json.loads(row)
            assert owner == module and kind != "ax"
            if name in declared:
                assert kind == "thm" and attrs[1][0] is False and name not in names
                names[name] = (module, declared[name])
                edges[name] = {n for n, _ in refs}
                seen.add(name)
        assert seen == set(declared)
    assert len(names) == 49
    source = (SRC / "ProbeA06.lean").read_text(encoding="utf-8")
    probe = directory / "ProbeA06.lean"
    probe.write_text(source + "\n" + "".join("#print axioms " + n + "\n" for n in names),
                     encoding="utf-8")
    axioms, trace = {}, []
    for line in run(["lean", "-j1", probe.name]).splitlines():
        if line.startswith(("CELL|", "STEP|")):
            trace.append(line)
            continue
        match = re.fullmatch(
            r"'(A06\.\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line
        )
        assert match and match[1] not in axioms, line
        used = set(match[2].split(", ")) if match[2] else set()
        assert used <= {"propext", "Classical.choice", "Quot.sound"}
        axioms[match[1]] = used
    assert set(axioms) == set(names)
    assert sorted(trace) == (OUT / "expected.txt").read_text(encoding="utf-8").splitlines()

    def closure(root):
        found, todo = set(), [root]
        while todo:
            name = todo.pop()
            if name not in found:
                found.add(name)
                todo.extend(edges.get(name, ()))
        return found

    assert {"A06.sameFailures", "A06.inheritedHit", "A06.minimalProbes", "A06.fullTrace",
            "A06.exactImage", "A06.minimumCount", "Joint637.Scope.executableLeast",
            "S7.Finite.checked"} <= closure("A06.integration")
    assert {"Joint637.Scope.robust", "Joint637.Scope.executableLeast"} <= closure("A06.unsafeOnRevocation")
    assert "A06.residualEq" in closure("A06.historyEq")
    targets = set(names) | {"Joint637.Scope.robust", "Joint637.Scope.executableLeast",
                            "S7.Finite.checked", "S7.Finite.sub", "S7.Finite.found"}
    write_table("proofs.tsv", [("name", "module", "line", "axioms", "selected_body_references")] + [
        (n, *names[n], join(axioms[n]), join(edges[n] & targets)) for n in names
    ])
    save("lean.json", dict(sources=modules, readings=len(trace), declarations=len(names),
                           no_axioms=sum(not ax for ax in axioms.values())))
    print("A05→A06 Lean: 49 declarations, proof links and 112/112 readouts verified.")


if __name__ == "__main__":
    replay()
    check_pairs()
